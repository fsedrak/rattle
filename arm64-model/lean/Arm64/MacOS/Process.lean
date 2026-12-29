-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.Calls
public import Arm64.MacOS.MachO
public import Arm64.Machine

/-! A process of macOS with one thread, from the first instruction of `main` to its end. Its
system calls are `write`, `exit` and those of `Calls.lean`. What the model does not decide, such as
how many bytes a write takes or what a file has in it, is a `Choice`, and a program is correct only
if it is for every choice. -/

@[expose] public section
namespace Arm64.MacOS

/-- How a system call ends. Bytes may be out even if a write then fails. -/
inductive Reply
  | done
  | fails (errno : BitVec 64)
  /-- The signal SIGPIPE ends the process, as nobody can read what it writes. Only for `write` -/
  | kills
  deriving DecidableEq, Repr

structure Choice where
  /-- macOS clears X18 whenever it interrupts a program, so X18 may change at each step. -/
  x18 : BitVec 64 := 0
  /-- The bytes that a write has put out -/
  sent : Nat := 0
  /-- What a call of `Calls.lean` has put into memory, and what it answers if it does not fail -/
  got : List (BitVec 8) := []
  answer : BitVec 64 := 0
  reply : Reply := .done
  /-- X1 and the flags N, Z and V after a system call -/
  x1 : BitVec 64 := 0
  flags : Flags := default

inductive Status
  | running
  /-- With the byte that the parent process sees. -/
  | exited (status : BitVec 8)
  /-- By SIGPIPE, at a write -/
  | killed
  /-- By SIGTRAP, at the instruction `BRK #1`, which `__builtin_trap` becomes -/
  | trapped
  deriving DecidableEq, Repr

/-- What passes between the process and macOS -/
inductive Event
  /-- Bytes that went to a file descriptor -/
  | wrote (fd : BitVec 32) (bytes : List (BitVec 8))
  /-- A call of `Calls.lean`: its number, its arguments, what macOS read at each address, a path with
  its last zero, what macOS put into memory, and the answer, or the error if it failed -/
  | asked (number : Nat) (arguments : List (BitVec 64)) (taken : List (List (BitVec 8)))
      (got : List (BitVec 8)) (answer : BitVec 64) (failed : Bool)
  deriving DecidableEq, Repr

/-- What a write put out -/
def Event.bytes : Event → List (BitVec 8)
  | .wrote _ bytes => bytes
  | .asked .. => []

structure Process where
  machine : Machine
  status : Status

def bytesAt (m : Memory) (a : Addr) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m.byte (a + .ofNat 64 i)

/-- `s` with any value in X18. -/
def withX18 (s : Machine) (v : BitVec 64) : Machine :=
  { s with regs := { s.regs with x := s.regs.x.set 18 v } }

/-- `s` when a system call returns. The carry flag tells of an error. -/
def returned (s : Machine) (c : Choice) (x0 : BitVec 64) (error : Bool) : Machine :=
  { s with regs := { s.regs with
      x := ((s.regs.x.set 0 x0).set 1 c.x1).set 18 c.x18
      pc := s.regs.pc + 4#64
      flags := { c.flags with c := error } } }

/-- `write(x0, x1, x2)`. The model leaves out buffers that the program may not read, and sizes that
macOS refuses. -/
def write (s : Machine) (c : Choice) : Option (List Event × Process) := do
  let a := s.regs.x[1]
  let n := s.regs.x[2].toNat
  guard (n < 2 ^ 31 ∧ a.toNat + n ≤ 2 ^ 47 ∧ s.mem.allows (·.read) a n = true)
  guard (c.sent ≤ n)
  let out : List Event := [.wrote (s.regs.x[0].setWidth 32) (bytesAt s.mem a c.sent)]
  match c.reply with
  | .done => return (out, ⟨returned s c (.ofNat 64 c.sent) false, .running⟩)
  | .fails errno => do
    guard (errno ≠ 0 ∧ errno.toNat < 4096)
    return (out, ⟨returned s c errno true, .running⟩)
  | .kills => return (out, ⟨s, .killed⟩)

/-- An argument of a system call -/
def argument (s : Machine) (index : Nat) : BitVec 64 := s.regs.x[index]?.getD 0#64

/-- Whether macOS may use `n` bytes from `a` in the way that `right` says -/
def usable (m : Memory) (right : Perm → Bool) (a : Addr) (n : Nat) : Bool :=
  decide (n < 2 ^ 31 ∧ a.toNat + n ≤ 2 ^ 47) && m.allows right a n

/-- Whether a call may have put `got` where it says -/
def fits (s : Machine) (got : List (BitVec 8)) : Option (Nat × Extent) → Bool
  | none => got.isEmpty
  | some (i, size) =>
    let a := argument s i
    let n := size.size s.mem (argument s) a
    usable s.mem (·.write) a n && decide (got.length ≤ n)

/-- Memory after that -/
def filled (s : Machine) (got : List (BitVec 8)) : Option (Nat × Extent) → Memory
  | none => s.mem
  | some (i, _) => fill s.mem (argument s i) got

/-- Whether this can be the answer if the call does not fail -/
def answers (got : List (BitVec 8)) (answer : BitVec 64) : Option (Nat × Extent) → Bool
  | some (_, .argument _) => answer == .ofNat 64 got.length
  | some (_, .exactly n) => got.length == n
  | _ => true

/-- What macOS read for a call -/
def taken (s : Machine) (call : Call) : List (List (BitVec 8)) :=
  call.reads.map fun (i, size) =>
    bytesAt s.mem (argument s i) (size.size s.mem (argument s) (argument s i))

/-- Whether macOS may read all of it -/
def readable (s : Machine) (call : Call) : Bool :=
  call.reads.all fun (i, size) =>
    usable s.mem (·.read) (argument s i) (size.size s.mem (argument s) (argument s i))

/-- A call of `Calls.lean`. The model leaves out addresses that the program may not use so. What macOS
puts into memory may be there even if the call then fails. -/
def ask (s : Machine) (c : Choice) (call : Call) : Option (List Event × Process) := do
  guard (readable s call && fits s c.got call.fills)
  let after := { s with mem := filled s c.got call.fills }
  let event : BitVec 64 → Bool → Event :=
    .asked call.number ((List.range call.count).map (argument s)) (taken s call) c.got
  match c.reply with
  | .done => do
    guard (answers c.got c.answer call.fills)
    return ([event c.answer false], ⟨returned after c c.answer false, .running⟩)
  | .fails errno => do
    guard (errno ≠ 0 ∧ errno.toNat < 4096)
    return ([event errno true], ⟨returned after c errno true, .running⟩)
  | .kills => none

/-- One instruction or system call, for a choice. `none` if the process has ended, the choice is not
possible, or the model makes no claim, as for faults and all other system calls. -/
def Process.step (p : Process) (c : Choice) : Option (List Event × Process) :=
  match p.status, p.machine.step with
  | .running, .ok t => some ([], ⟨withX18 t c.x18, .running⟩)
  | .running, .error (.exit (.svc 0x80#16)) =>
    if p.machine.regs.x[16] = 1#64 then
      some ([], ⟨p.machine, .exited (p.machine.regs.x[0].setWidth 8)⟩)
    else if p.machine.regs.x[16] = 4#64 then write p.machine c
    else (callOf p.machine.regs.x[16].toNat).bind (ask p.machine c)
  | .running, .error (.exit (.brk 1#16)) => some ([], ⟨p.machine, .trapped⟩)
  | _, _ => none

/-- `q` follows from `p` in so many steps, with these events. -/
inductive Process.Runs : Process → Nat → List Event → Process → Prop
  | refl (p : Process) : Runs p 0 [] p
  | step {p q r : Process} {c : Choice} {n : Nat} {e es : List Event}
      (first : p.step c = some (e, q)) (rest : Runs q n es r) : Runs p (n + 1) (e ++ es) r

/-- The stack below SP that a program surely has. -/
abbrev stackBytes : Nat := 65536

/-- What a program is started with: the arguments, of which the first is usually its name, and the
variables of its environment. They are in the `room` bytes from SP up. -/
structure Inputs where
  arguments : List (List (BitVec 8))
  variables : List (List (BitVec 8))
  room : Nat

/-- At `table` are the addresses of these texts, and then a zero. Each text ends with its only zero.
All of it is between `low` and `high`. -/
structure Table (m : Memory) (low high table : Nat) (texts : List (List (BitVec 8))) : Prop where
  inside : low ≤ table ∧ table + 8 * texts.length + 8 ≤ high
  each : ∀ i text, texts[i]? = some text → ∃ a,
    m.read (.ofNat 64 (table + 8 * i)) 8 = .ofNat 64 a ∧ low ≤ a ∧ a + text.length < high ∧
    (∀ k b, text[k]? = some b → m.byte (.ofNat 64 (a + k)) = b ∧ b ≠ 0#8) ∧
    m.byte (.ofNat 64 (a + text.length)) = 0#8
  last : m.read (.ofNat 64 (table + 8 * texts.length)) 8 = 0#64

/-- dyld has just called `main` of the file, which is loaded `slide` bytes above its addresses.
Nothing is assumed of the other registers and the rest of memory. -/
structure Started (f : File) (image : Image) (slide : Addr) (inputs : Inputs) (p : Process) : Prop where
  parsed : parse f = some image
  running : p.status = .running
  slideAligned : slide.toNat % pageBytes = 0
  /-- The image is below the end of user memory, as it is below 2^40 before the slide. -/
  slideLow : slide.toNat < 2 ^ 46
  loaded : image.In f slide p.machine.mem
  pc : p.machine.regs.pc = slide + .ofNat 64 image.entry
  stackAligned : p.machine.regs.x[31].toNat % 16 = 0
  stackLow : stackBytes ≤ p.machine.regs.x[31].toNat ∧ p.machine.regs.x[31].toNat < 2 ^ 47
  stack : ∀ i, i < stackBytes →
    p.machine.mem.perm (p.machine.regs.x[31] - .ofNat 64 (i + 1)) = ⟨true, true, false⟩
  /-- The stack is outside the image. -/
  apart : ∀ i a, i < stackBytes → (image.segmentAt a).isSome →
    p.machine.regs.x[31] - .ofNat 64 (i + 1) ≠ slide + .ofNat 64 a
  roomLow : p.machine.regs.x[31].toNat + inputs.room < 2 ^ 47
  room : ∀ i, i < inputs.room → p.machine.mem.perm (p.machine.regs.x[31] + .ofNat 64 i) = ⟨true, true, false⟩
  /-- So are the inputs. -/
  roomApart : ∀ i a, i < inputs.room → (image.segmentAt a).isSome →
    p.machine.regs.x[31] + .ofNat 64 i ≠ slide + .ofNat 64 a
  few : inputs.arguments.length < 2 ^ 31
  /-- `main` has them as `argc`, `argv` and `envp`, of which the first is an `int`. -/
  count : p.machine.regs.x[0].setWidth 32 = .ofNat 32 inputs.arguments.length
  arguments : Table p.machine.mem p.machine.regs.x[31].toNat (p.machine.regs.x[31].toNat + inputs.room)
    p.machine.regs.x[1].toNat inputs.arguments
  variables : Table p.machine.mem p.machine.regs.x[31].toNat (p.machine.regs.x[31].toNat + inputs.room)
    p.machine.regs.x[2].toNat inputs.variables

/-- However macOS loads the file and answers its calls, the program never leaves what the model
describes, ends after a bounded number of steps, and `post` holds of what it was started with, its
status and its events. -/
structure Correct (f : File) (post : Inputs → Status → List Event → Prop) : Prop where
  loadable : (parse f).isSome
  goesOn : ∀ {image slide inputs p n es q}, Started f image slide inputs p → p.Runs n es q →
    q.status = .running → ∃ c r, q.step c = some r
  ends : ∀ {image slide inputs p}, Started f image slide inputs p → ∃ most, ∀ n es q, p.Runs n es q → n ≤ most
  result : ∀ {image slide inputs p n es q}, Started f image slide inputs p → p.Runs n es q →
    q.status ≠ .running → post inputs q.status es

end Arm64.MacOS
