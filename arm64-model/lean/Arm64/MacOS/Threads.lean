-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.Process

/-! A process of macOS with threads that share its memory. One thread after another does a step, in
any order, and each step is one instruction or system call of `Process.lean`, or a call that starts,
ends, delays or wakes a thread.

A processor may reorder what threads do, so this is right only for programs without races: two threads
must never be about to use the same bytes, one of them to write, unless both do so with one of the
ordered instructions, at the same address and size. Arm's memory model promises that such a program
can't tell the difference. `CorrectThreads` asks for a proof that there is no race. -/

@[expose] public section
namespace Arm64

/-- Bytes that a step uses -/
structure Access where
  address : Addr
  bytes : Nat
  writes : Bool
  /-- By LDAR, by STLR, or by an atomic instruction that both acquires and releases -/
  ordered : Bool
  deriving DecidableEq, Repr

/-- What an instruction uses -/
def Prog.accesses {α : Type} (m : Memory) : Prog α → List Access
  | .ret _ | .exit _ => []
  | .ask (.load a n o) k => ⟨a, n, false, o.acquire && !o.weak⟩ :: (k (m.read a n)).accesses m
  | .ask (.store a n v o) k => ⟨a, n, true, o.release⟩ :: (k ()).accesses (m.write a n v)
  | .ask (.modify a n f o) k =>
    ⟨a, n, true, o.acquire && o.release⟩ :: (k (m.read a n)).accesses (m.write a n (f (m.read a n)))
  | .ask (.barrier ..) k => (k ()).accesses m

/-- Whether they have a byte in common -/
def Access.meets (a b : Access) : Bool :=
  decide ((b.address - a.address).toNat < a.bytes ∧ 0 < b.bytes ∨
    (a.address - b.address).toNat < b.bytes ∧ 0 < a.bytes)

/-- Whether they race if two threads are about to do them -/
def Access.clashes (a b : Access) : Bool :=
  a.meets b && (a.writes || b.writes) &&
    !(a.ordered && b.ordered && a.address == b.address && a.bytes == b.bytes)

namespace MacOS

/-! ## The calls for threads. Those with a negative number are Mach's. -/

/-- `task_self_trap()`: a name for the process itself -/
abbrev taskCall : BitVec 64 := -28#64
/-- `thread_get_special_reply_port()`: where the thread gets answers -/
abbrev replyCall : BitVec 64 := -50#64
/-- `mach_msg2_trap`: sends a message, and waits for the answer -/
abbrev messageCall : BitVec 64 := -47#64
/-- `_kernelrpc_mach_port_deallocate_trap(task, name)`: forgets a name, here that of a new thread -/
abbrev forgetCall : BitVec 64 := -18#64
/-- `bsdthread_terminate(stack, size, thread, semaphore)`: ends the thread -/
abbrev endCall : BitVec 64 := 361#64
/-- `ulock_wait(kind, address, expected, microseconds)`: may delay the thread while the word at
`address` is `expected`, until another one wakes it, and also ends for no reason -/
abbrev waitCall : BitVec 64 := 515#64
/-- `ulock_wake(kind, address, 0)`: wakes one such thread or all -/
abbrev wakeCall : BitVec 64 := 516#64

/-- The size of the message that starts a thread. After 24 bytes for Mach come a description of the
format, what the state is and how many words it has, and the state: X0 to X30, SP, PC and the flags. -/
abbrev startBytes : Nat := 312

/-- `thread_create_running`, as X1 to X7 ask for it. `reply` is where the answer goes. -/
def asksStart (task : BitVec 32) (s : Machine) : Bool :=
  let reply := s.regs.x[3].extractLsb' 32 32
  s.regs.x[1] == 0x200000003#64 && s.regs.x[2] == 0x13800001513#64 &&
  s.regs.x[3].extractLsb' 0 32 == task && s.regs.x[4] == 0xD5400000000#64 &&
  s.regs.x[5] == reply.setWidth 64 <<< 32 && s.regs.x[7] == 0#64

/-- Whether the message is one that starts a thread with these registers, and flags that are clear -/
def startsWell (m : Memory) (a : Addr) : Bool :=
  m.read (a + 24#64) 8 == 0x100000000#64 && m.read (a + 32#64) 8 == 0x4400000006#64 &&
  m.read (a + 304#64) 8 == 0#64

/-- The registers that the message at `a` gives a thread -/
def startState (m : Memory) (a : Addr) (v : Vector (BitVec 128) 32) (x18 : BitVec 64) : Regs where
  x := (Vector.ofFn fun k => m.read (a + .ofNat 64 (40 + 8 * k.val)) 8).set 18 x18
  v := v
  pc := m.read (a + 296#64) 8
  flags := default

/-- A process. Thread 0 is the one that runs `main`. -/
structure Threads where
  mem : Memory
  /-- `none` if there is no thread of this number yet, or not any more -/
  regs : Nat → Option Regs
  /-- How many have been started -/
  count : Nat
  /-- The name that the process has for itself -/
  task : BitVec 32
  status : Status

/-- Which thread is next, and what may happen then -/
structure Turn where
  thread : Nat
  choice : Choice := {}
  /-- Whether a call for threads says that it failed -/
  failed : Bool := false
  /-- What a new thread has in its vector registers -/
  v : Vector (BitVec 128) 32 := .replicate 32 0

def put {α : Type} (f : Nat → α) (k : Nat) (a : α) : Nat → α := fun j => if j = k then a else f j

/-- The process after its thread `i` has gone on -/
def Threads.withRegs (p : Threads) (i : Nat) (r : Option Regs) : Threads :=
  { p with regs := put p.regs i r }

/-- A call that only answers. The model says nothing of the answer. -/
def Threads.answer (p : Threads) (t : Turn) (s : Machine) (x0 : BitVec 64) : Threads :=
  p.withRegs t.thread (some (returned s t.choice x0 t.failed).regs)

/-- Starts a thread if macOS wants to. The answer is put where the message is. Its first word has the
highest bit set if there is a new thread. The buffer is in X0 and its size in the low half of X6. -/
def Threads.start (p : Threads) (t : Turn) (s : Machine) : Option Threads := do
  let a := s.regs.x[0]
  let room := (s.regs.x[6].setWidth 32).toNat
  guard (asksStart p.task s && s.regs.x[6].extractLsb' 32 32 == 0#32 && startsWell s.mem a)
  guard (usable s.mem (·.read) a startBytes && usable s.mem (·.write) a room)
  guard (startBytes ≤ room ∧ 4 ≤ t.choice.got.length ∧ t.choice.got.length ≤ room)
  let q := { p.answer t s t.choice.answer with mem := fill s.mem a t.choice.got }
  if t.choice.answer = 0#64 ∧ (q.mem.read a 4).getLsbD 31 then
    return { q with
      regs := put q.regs p.count (some (startState s.mem a t.v t.choice.x1))
      count := p.count + 1 }
  else return q

/-- Whether the thread is at a system call -/
def Machine.calls (s : Machine) : Bool :=
  match s.step with
  | .error (.exit (.svc 0x80#16)) => true
  | _ => false

/-- A call for threads -/
def Threads.call (p : Threads) (t : Turn) (s : Machine) : Option Threads :=
  let number := s.regs.x[16]
  if number = taskCall then some (p.answer t s (p.task.setWidth 64))
  else if number = replyCall ∨ number = forgetCall ∨ number = waitCall ∨ number = wakeCall then
    some (p.answer t s t.choice.answer)
  else if number = messageCall then p.start t s
  else if number = endCall ∧ s.regs.x[0] = 0#64 ∧ s.regs.x[1] = 0#64 ∧ s.regs.x[2] = 0#64 ∧
      s.regs.x[3] = 0#64 then some (p.withRegs t.thread none)
  else none

/-- One step of one thread. `none` if there is no such thread, the choice is not possible, or the model
makes no claim. A thread that ends the process ends all of them. -/
def Threads.step (p : Threads) (t : Turn) : Option (List Event × Threads) :=
  match p.status, p.regs t.thread with
  | .running, some r =>
    let s : Machine := ⟨r, p.mem⟩
    match if s.calls then p.call t s else none with
    | some q => some ([], q)
    | none => (Process.step ⟨s, .running⟩ t.choice).map fun (es, q) =>
      (es, { p.withRegs t.thread (some q.machine.regs) with mem := q.machine.mem, status := q.status })
  | _, _ => none

/-! ## Races -/

/-- What macOS uses for a call -/
def callAccesses (s : Machine) : List Access :=
  let number := s.regs.x[16]
  let passed (writes : Bool) (it : Nat × Extent) : Access :=
    ⟨argument s it.1, it.2.size s.mem (argument s) (argument s it.1), writes, false⟩
  if number = 4#64 then [⟨s.regs.x[1], s.regs.x[2].toNat, false, false⟩]
  else if number = waitCall then [⟨s.regs.x[1], 4, false, true⟩]
  else if number = messageCall then [⟨s.regs.x[0], (s.regs.x[6].setWidth 32).toNat, true, false⟩]
  else match callOf number.toNat with
    | some call => call.reads.map (passed false) ++ call.fills.toList.map (passed true)
    | none => []

/-- What the next step of a thread uses -/
def Machine.accesses (s : Machine) : List Access :=
  if s.calls then callAccesses s
  else match decode (s.mem.read s.regs.pc 4) with
    | some i => (exec i s.regs).accesses s.mem
    | none => []

/-- Two threads are about to use the same bytes, and the order matters. -/
def Threads.Races (p : Threads) : Prop :=
  ∃ i j r r' a b, i ≠ j ∧ p.regs i = some r ∧ p.regs j = some r' ∧
    a ∈ Machine.accesses ⟨r, p.mem⟩ ∧ b ∈ Machine.accesses ⟨r', p.mem⟩ ∧ a.clashes b = true

/-- The same, as a test for the first `count` threads -/
def Threads.races (p : Threads) : Bool :=
  let all := (List.range p.count).filterMap fun i =>
    (p.regs i).map fun r => (i, Machine.accesses ⟨r, p.mem⟩)
  all.any fun (i, as) => all.any fun (j, bs) =>
    decide (i < j) && as.any fun a => bs.any fun b => a.clashes b

/-! ## Programs -/

/-- `q` follows from `p` in so many steps, with these events. -/
inductive Threads.Runs : Threads → Nat → List Event → Threads → Prop
  | refl (p : Threads) : Runs p 0 [] p
  | step {p q r : Threads} {t : Turn} {n : Nat} {e es : List Event}
      (first : p.step t = some (e, q)) (rest : Runs q n es r) : Runs p (n + 1) (e ++ es) r

/-- A process that has only the thread of `p` -/
def alone (p : Process) (task : BitVec 32) : Threads where
  mem := p.machine.mem
  regs := fun i => if i = 0 then some p.machine.regs else none
  count := 1
  task := task
  status := p.status

/-- However macOS loads the file, answers its calls and shares time between its threads, no thread
leaves what the model describes, no two race, and if the process ends then `post` holds of what it was
started with, its status and its events, which are those of all threads in one order.

This does not say that it ends. In the model a thread that waits can always go on, so it does not say
either that no thread waits forever. -/
structure CorrectThreads (f : File) (post : Inputs → Status → List Event → Prop) : Prop where
  loadable : (parse f).isSome
  goesOn : ∀ {image slide inputs p task n es q}, Started f image slide inputs p →
    (alone p task).Runs n es q → q.status = .running →
    ∀ i, (q.regs i).isSome → ∃ t r, t.thread = i ∧ q.step t = some r
  noRace : ∀ {image slide inputs p task n es q}, Started f image slide inputs p →
    (alone p task).Runs n es q → q.status = .running → ¬q.Races
  result : ∀ {image slide inputs p task n es q}, Started f image slide inputs p →
    (alone p task).Runs n es q → q.status ≠ .running → post inputs q.status es

end MacOS
end Arm64
