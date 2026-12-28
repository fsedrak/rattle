-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Decode
public import Arm64.Exec

/-! One processor that runs user code by itself: no other processor, device or interrupt changes
its memory or registers. -/

@[expose] public section
namespace Arm64

structure Machine where
  regs : Regs
  mem : Memory

/-- Why a machine takes no step. The model does not say what a data abort leaves in memory or in the
registers that a load would have written: processors may have done a part of the instruction. -/
inductive Stop
  /-- The instruction ends in the kernel, or is one that the model leaves out. -/
  | exit (x : Exit)
  /-- The model has no instruction for this word. -/
  | unmodelled (word : BitVec 32)
  /-- The program may not read or write these bytes. -/
  | dataAbort (a : Addr) (bytes : Nat)
  /-- The program may not run code at PC. -/
  | fetchAbort
  | pcAlignment
  deriving DecidableEq, Repr

/-- Runs a tree of requests. -/
def Prog.run {α : Type} (m : Memory) : Prog α → Except Stop (α × Memory)
  | .ret a => .ok (a, m)
  | .exit x => .error (.exit x)
  | .ask (.load a n _) k =>
    if m.allows (·.read) a n then (k (m.read a n)).run m else .error (.dataAbort a n)
  | .ask (.store a n v _) k =>
    if m.allows (·.write) a n then (k ()).run (m.write a n v) else .error (.dataAbort a n)
  | .ask (.modify a n f _) k =>
    if m.allows (·.read) a n && m.allows (·.write) a n then
      (k (m.read a n)).run (m.write a n (f (m.read a n)))
    else .error (.dataAbort a n)
  | .ask (.barrier ..) k => (k ()).run m

/-- Runs `i` as the instruction at PC. -/
def Machine.run (s : Machine) (i : Instr) : Except Stop Machine :=
  match (exec i s.regs).run s.mem with
  | .ok ((_, regs), mem) => .ok ⟨regs, mem⟩
  | .error e => .error e

/-- Fetches, decodes and runs one instruction. -/
def Machine.step (s : Machine) : Except Stop Machine :=
  let pc := s.regs.pc
  if pc.extractLsb' 0 2 ≠ 0#2 then .error .pcAlignment
  else if pc.extractLsb' 56 8 ≠ 0#8 then .error (.exit .stuck)
  else if !s.mem.allows (·.exec) pc 4 then .error .fetchAbort
  else match decode (s.mem.read pc 4) with
    | none => .error (.unmodelled (s.mem.read pc 4))
    | some i => s.run i

/-- `t` follows from `s` in any number of steps. -/
inductive Machine.Steps : Machine → Machine → Prop
  | refl (s : Machine) : Steps s s
  | step {s t u : Machine} (first : s.step = .ok t) (rest : Steps t u) : Steps s u

/-- Runs at most `fuel` steps. Returns the last state, why it stopped if it did, and the steps
left. -/
def Machine.runFor : Nat → Machine → Machine × Option Stop × Nat
  | 0, s => (s, none, 0)
  | fuel + 1, s => match s.step with
    | .ok t => t.runFor fuel
    | .error e => (s, some e, fuel + 1)

end Arm64
