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

/-- Runs one instruction on a machine whose registers and memory are symbols. -/
macro "run_instr" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Machine.run, exec, execPlain, sized, reg, regSp, setReg, setRegSp, setFlags, next, jumpBy,
    Regs.get, Regs.getSp, Regs.set, Regs.setSp, Prog.run, addSub, addWithCarry, shiftBy, logic,
    logicFlags, holds, writeback, base, accessOf, transfer, load, untagged, Sem.request, bind,
    StateT.bind, Prog.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, $extra,*])

end Arm64
