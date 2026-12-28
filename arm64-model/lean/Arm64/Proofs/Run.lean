-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Machine
public import Arm64.Proofs.Memory

/-! Tools for proofs about code: where it is loaded, one step of it, and runs. -/

public section
namespace Arm64

theorem Machine.Steps.trans {s t u : Machine} (h : s.Steps t) (k : t.Steps u) : s.Steps u := by
  induction h with
  | refl => exact k
  | step first _ ih => exact .step first (ih k)

theorem Machine.Steps.one {s t : Machine} (h : s.step = .ok t) : s.Steps t := .step h (.refl t)

/-- The address of word `i` of code at `entry`. -/
@[expose] def wordAt (entry : Addr) (i : Nat) : Addr := entry + BitVec.ofNat 64 (4 * i)

/-- Memory holds `code` at `entry`, which may run it and lies where addresses have no tag. -/
@[expose] def CodeAt (m : Memory) (entry : Addr) (code : List (BitVec 32)) : Prop :=
  entry.toNat % 4 = 0 ∧ entry.toNat + 4 * code.length ≤ 2 ^ 56 ∧
    ∀ i, (h : i < code.length) →
      m.read (wordAt entry i) 4 = code[i] ∧ m.allows (·.exec) (wordAt entry i) 4 = true

/-- A step at word `i` runs the instruction that the word decodes to. -/
theorem step_code {s : Machine} {entry : Addr} {code : List (BitVec 32)} (i : Nat) {instr : Instr}
    (loaded : CodeAt s.mem entry code) (pc : s.regs.pc = wordAt entry i)
    (inside : i < code.length) (known : decode code[i] = some instr) : s.step = s.run instr := by
  obtain ⟨aligned, low, words⟩ := loaded
  obtain ⟨word, exec⟩ := words i inside
  have value : (wordAt entry i).toNat = entry.toNat + 4 * i := by
    simp only [wordAt, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a : (wordAt entry i).extractLsb' 0 2 = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, value, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    omega
  have b : (wordAt entry i).extractLsb' 56 8 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, value, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [Machine.step, pc, a, b, exec, word]
  simp [known]

/-- As `run_instr`, but leaves sums and differences as `addSub`. -/
macro "run_instr_folded" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Machine.run, exec, execPlain, sized, reg, regSp, setReg, setRegSp, setFlags, next, jumpBy,
    Regs.get, Regs.getSp, Regs.set, Regs.setSp, Prog.run, shiftBy, logic,
    logicFlags, holds, writeback, base, accessOf, transfer, load, untagged, Sem.request, bind,
    StateT.bind, Prog.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, $extra,*])

/-- Runs one instruction on a machine whose registers and memory are symbols. -/
macro "run_instr" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  run_instr_folded [addSub, addWithCarry, $extra,*])

theorem addSub_sub {n : Nat} (x y : BitVec n) : (addSub 1#1 x y).1 = x - y := by
  cases n with
  | zero => exact (BitVec.eq_nil _).trans (BitVec.eq_nil _).symm
  | succ n =>
    simp only [addSub, addWithCarry, if_true, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
      BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp

theorem addSub_add {n : Nat} (x y : BitVec n) : (addSub 0#1 x y).1 = x + y := by
  simp [addSub, addWithCarry]

theorem addSub_n {n : Nat} (op : BitVec 1) (x y : BitVec n) :
    (addSub op x y).2.n = (addSub op x y).1.msb := by
  simp only [addSub, addWithCarry]
  split <;> rfl

theorem addSub_z {n : Nat} (op : BitVec 1) (x y : BitVec n) :
    (addSub op x y).2.z = ((addSub op x y).1 == 0#n) := by
  simp only [addSub, addWithCarry]
  split <;> rfl

theorem run_branchCond (s : Machine) (imm : BitVec 19) (k : BitVec 1) (cond : BitVec 4) :
    s.run (.branchCond imm k cond) = .ok { s with regs := { s.regs with
      pc := s.regs.pc +
        if holds cond s.regs.flags then (imm ++ 0b00#2).signExtend 64 else 4#64 } } := by
  cases h : holds cond s.regs.flags <;>
    simp [Machine.run, exec, next, jumpBy, Prog.run, bind, StateT.bind, Prog.bind, pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, get, getThe,
      MonadStateOf.get, StateT.get, h]

theorem holds_ne (f : Flags) : holds 1#4 f = !f.z := rfl
theorem holds_le (f : Flags) : holds 13#4 f = !(f.n == f.v && !f.z) := rfl

/-- `cmp rn, #0`. The simplifier goes around in circles on a write to register 31. -/
theorem run_cmp_zero (s : Machine) (rn : Reg) : s.run (.addSubImm 1 1 1 0 0 rn 31) =
    .ok { s with regs := { s.regs with
      pc := s.regs.pc + 4#64, flags := (addSub 1#1 (s.regs.getSp rn) 0#64).2 } } := by
  have h : s.run (.addSubImm 1 1 1 0 0 rn 31) = .ok { s with regs := { s.regs with
      pc := s.regs.pc + 4#64
      flags := (addSub 1#1 ((s.regs.getSp rn).setWidth 64) ((0#12).setWidth 64 <<< 0)).2 } } := rfl
  rw [h, BitVec.setWidth_eq]
  rfl

/-- A comparison with zero never overflows. -/
theorem addSub_zero_v {n : Nat} (x : BitVec n) : (addSub 1#1 x 0#n).2.v = false := by
  have h : (addSub 1#1 x 0#n).2.v =
      (x.msb == (~~~(0#n)).msb && (addSub 1#1 x 0#n).1.msb != x.msb) := by
    simp only [addSub, addWithCarry, if_true]
  rw [h, addSub_sub]
  simp

end Arm64
