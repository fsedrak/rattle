-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.MachO
public import Arm64.Machine

/-! A process of macOS with one thread, from the first instruction of `main` to its end. It has two
system calls, `write` and `exit`. What the model does not decide, such as how many bytes a write
takes, is a `Choice`, and a program is correct only if it is for every choice. -/

@[expose] public section
namespace Arm64.MacOS

/-- How a write ends. Bytes may be out even if it then fails. -/
inductive Reply
  | done
  | fails (errno : BitVec 64)
  /-- The signal SIGPIPE ends the process, as nobody can read what it writes. -/
  | kills
  deriving DecidableEq, Repr

structure Choice where
  /-- macOS clears X18 whenever it interrupts a program, so X18 may change at each step. -/
  x18 : BitVec 64 := 0
  /-- The bytes that a write has put out -/
  sent : Nat := 0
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

/-- Bytes that went to a file descriptor. -/
structure Event where
  fd : BitVec 32
  bytes : List (BitVec 8)
  deriving DecidableEq, Repr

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
  let out : List Event := [⟨s.regs.x[0].setWidth 32, bytesAt s.mem a c.sent⟩]
  match c.reply with
  | .done => return (out, ⟨returned s c (.ofNat 64 c.sent) false, .running⟩)
  | .fails errno => do
    guard (errno ≠ 0 ∧ errno.toNat < 4096)
    return (out, ⟨returned s c errno true, .running⟩)
  | .kills => return (out, ⟨s, .killed⟩)

/-- One instruction or system call, for a choice. `none` if the process has ended, the choice is not
possible, or the model makes no claim, as for faults and all other system calls. -/
def Process.step (p : Process) (c : Choice) : Option (List Event × Process) :=
  match p.status, p.machine.step with
  | .running, .ok t => some ([], ⟨withX18 t c.x18, .running⟩)
  | .running, .error (.exit (.svc 0x80#16)) =>
    if p.machine.regs.x[16] = 1#64 then
      some ([], ⟨p.machine, .exited (p.machine.regs.x[0].setWidth 8)⟩)
    else if p.machine.regs.x[16] = 4#64 then write p.machine c
    else none
  | .running, .error (.exit (.brk 1#16)) => some ([], ⟨p.machine, .trapped⟩)
  | _, _ => none

/-- `q` follows from `p` in so many steps, with these events. -/
inductive Process.Runs : Process → Nat → List Event → Process → Prop
  | refl (p : Process) : Runs p 0 [] p
  | step {p q r : Process} {c : Choice} {n : Nat} {e es : List Event}
      (first : p.step c = some (e, q)) (rest : Runs q n es r) : Runs p (n + 1) (e ++ es) r

/-- The stack below SP that a program surely has. -/
abbrev stackBytes : Nat := 65536

/-- dyld has just called `main` of the file, which is loaded `slide` bytes above its addresses.
Nothing is assumed of the other registers and the rest of memory. -/
structure Started (f : File) (image : Image) (slide : Addr) (p : Process) : Prop where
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

/-- However macOS loads the file and answers its calls, the program never leaves what the model
describes, ends after a bounded number of steps, and `post` holds of its status and output. -/
structure Correct (f : File) (post : Status → List Event → Prop) : Prop where
  loadable : (parse f).isSome
  goesOn : ∀ {image slide p n es q}, Started f image slide p → p.Runs n es q →
    q.status = .running → ∃ c r, q.step c = some r
  ends : ∀ {image slide p}, Started f image slide p → ∃ most, ∀ n es q, p.Runs n es q → n ≤ most
  result : ∀ {image slide p n es q}, Started f image slide p → p.Runs n es q →
    q.status ≠ .running → post q.status es

end Arm64.MacOS
