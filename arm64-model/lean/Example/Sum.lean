-- SPDX-License-Identifier: Apache-2.0
import Arm64.Proofs.Run

/-! The machine code that Apple clang 21 makes of `sum` in `../example/sum.c` with -O1 is correct:
for every array and length, wherever the code is loaded, it returns the sum of the array to its
caller and leaves memory and the other registers alone. `../test/example.sh` compiles the file again
and checks that the bytes in the Mach-O executable are still those of `code`. -/

namespace Arm64.Example

/-- `_sum`, as the executable has it. -/
def code : List (BitVec 32) := [
  0xD2800008#32,  -- mov  x8, #0
  0xB40000A1#32,  -- cbz  x1, 6
  0xF8408409#32,  -- ldr  x9, [x0], #8
  0x8B080128#32,  -- add  x8, x9, x8
  0xF1000421#32,  -- subs x1, x1, #1
  0x54FFFFA1#32,  -- b.ne 2
  0xAA0803E0#32,  -- mov  x0, x8
  0xD65F03C0#32]  -- ret

/-- Element `i` of the array of 64-bit numbers at `a`. -/
def element (m : Memory) (a : Addr) (i : Nat) : BitVec 64 := m.read (a + .ofNat 64 (8 * i)) 8

/-- The sum of the first `n` elements, modulo 2^64. -/
def total (m : Memory) (a : Addr) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => total m a n + element m a n

/-- `sum(a, n)` has just been called. -/
structure Called (s : Machine) (entry a : Addr) (n : Nat) : Prop where
  loaded : CodeAt s.mem entry code
  pc : s.regs.pc = entry
  x0 : s.regs.x[0] = a
  x1 : s.regs.x[1] = .ofNat 64 n
  /-- The array ends below the addresses that have a tag. -/
  fits : a.toNat + 8 * n ≤ 2 ^ 56
  readable : ∀ i, i < n → s.mem.allows (·.read) (a + .ofNat 64 (8 * i)) 8 = true

/-- `t` differs from `s` only in PC, the flags, and the registers that `sum` uses. -/
structure Keeps (s t : Machine) : Prop where
  mem : t.mem = s.mem
  v : t.regs.v = s.regs.v
  x : ∀ r, (h : r < 32) → r ≠ 0 → r ≠ 1 → r ≠ 8 → r ≠ 9 → t.regs.x[r] = s.regs.x[r]

/-- The state at the top of the loop, with `i` elements added and more to come. -/
structure Loop (s t : Machine) (entry a : Addr) (n i : Nat) : Prop where
  keeps : Keeps s t
  more : i < n
  pc : t.regs.pc = wordAt entry 2
  x0 : t.regs.x[0] = a + .ofNat 64 (8 * i)
  x1 : t.regs.x[1] = .ofNat 64 (n - i)
  x8 : t.regs.x[8] = total s.mem a i

/-- The loop is over. -/
structure Done (s t : Machine) (entry a : Addr) (n : Nat) : Prop where
  keeps : Keeps s t
  pc : t.regs.pc = wordAt entry 6
  x8 : t.regs.x[8] = total s.mem a n

variable {s t : Machine} {entry a : Addr} {n i : Nat}

/-- `s` with registers and PC changed. -/
private def go (s : Machine) (x : Vector (BitVec 64) 32) (pc : Addr) (f : Flags) : Machine :=
  ⟨⟨x, s.regs.v, pc, f⟩, s.mem⟩

theorem enter (h : Called s entry a n) :
    ∃ t, s.Steps t ∧ (Loop s t entry a n 0 ∨ Done s t entry a n) := by
  have small : n < 2 ^ 64 := by have := h.fits; omega
  let x := s.regs.x.set 8 0#64
  let s1 := go s x (entry + 4#64) s.regs.flags
  have one : s.step = .ok s1 := by
    rw [step_code 0 (instr := .moveWide 1 2 0 0 8) h.loaded (by simp [h.pc, wordAt]) (by decide)
      (by decide)]
    run_instr [s1, x, go, h.pc]
  have two : s1.step = .ok (go s x (wordAt entry (if n = 0 then 6 else 2)) s.regs.flags) := by
    rw [step_code (s := s1) 1 (instr := .compareBranch 1 0 5 1) h.loaded rfl (by decide)
      (by decide)]
    by_cases zero : n = 0
    · subst zero
      run_instr [s1, x, go, h.x1, wordAt, BitVec.add_assoc]
    · have : BitVec.ofNat 64 n ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      run_instr [s1, x, go, h.x1, this, zero, wordAt, BitVec.add_assoc]
  refine ⟨_, .step one (.one two), ?_⟩
  have keeps (pc) : Keeps s (go s x pc s.regs.flags) :=
    ⟨rfl, rfl, fun r hr _ _ h8 _ => by simp [go, x, Ne.symm h8]⟩
  by_cases zero : n = 0
  · subst zero
    exact .inr ⟨keeps _, rfl, by simp [go, x, total]⟩
  · exact .inl ⟨keeps _, by omega, by simp [go, zero], by simp [go, x, h.x0],
      by simp [go, x, h.x1], by simp [go, x, total]⟩

theorem again (h : Called s entry a n) (l : Loop s t entry a n i) :
    ∃ u, t.Steps u ∧ (Loop s u entry a n (i + 1) ∨ Done s u entry a n) := by
  have small : n < 2 ^ 61 := by have := h.fits; omega
  have more := l.more
  have loaded : CodeAt t.mem entry code := l.keeps.mem ▸ h.loaded
  let p := a + .ofNat 64 (8 * i)
  let e := element s.mem a i
  have tag : p.extractLsb' 56 8 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    have := h.fits
    simp only [p, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  have right : t.mem.allows (·.read) p 8 = true := by
    rw [l.keeps.mem]
    exact h.readable i more
  have value : t.mem.read p 8 = e := by
    rw [l.keeps.mem]
    rfl
  -- The four instructions of the loop
  let x1 := (t.regs.x.set 9 e).set 0 (p + 8#64)
  let t1 := go t x1 (wordAt entry 3) t.regs.flags
  have one : t.step = .ok t1 := by
    rw [step_code 2 (instr := .memImm9 3 0 1 8 1 0 9) loaded l.pc (by decide) (by decide)]
    run_instr [t1, x1, go, l.pc, l.x0, show a + BitVec.ofNat 64 (8 * i) = p from rfl, tag, right,
      value, wordAt, BitVec.add_assoc]
  let x2 := x1.set 8 (e + total s.mem a i)
  let t2 := go t x2 (wordAt entry 4) t.regs.flags
  have two : t1.step = .ok t2 := by
    rw [step_code (s := t1) 3 (instr := .addSubReg 1 0 0 0 8 0 9 8) loaded rfl (by decide)
      (by decide)]
    run_instr [t1, t2, x1, x2, go, l.x8, wordAt, BitVec.add_assoc]
  let left := BitVec.ofNat 64 (n - i)
  let x3 := x2.set 1 (left - 1#64)
  obtain ⟨f, zero, three⟩ : ∃ f : Flags, f.z = (left - 1#64 == 0#64) ∧
      t2.step = .ok (go t x3 (wordAt entry 5) f) := by
    rw [step_code (s := t2) 4 (instr := .addSubImm 1 1 1 0 1 1 1) loaded rfl (by decide)
      (by decide)]
    refine ⟨(addSub 1 left 1#64).2, ?_, ?_⟩
    · simp [addSub, addWithCarry, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
    · have minus (y : BitVec 64) : y + 18446744073709551615#64 = y - 1#64 :=
        (BitVec.sub_eq_add_neg y 1#64).symm
      run_instr [t2, x1, x2, x3, go, l.x1, wordAt, BitVec.add_assoc, left, minus]
  let last := left - 1#64 = 0#64
  have four : (go t x3 (wordAt entry 5) f).step =
      .ok (go t x3 (wordAt entry (if last then 6 else 2)) f) := by
    rw [step_code (s := go t x3 (wordAt entry 5) f) 5 (instr := .branchCond 0x7FFFD 0 1) loaded rfl
      (by decide) (by decide)]
    by_cases hl : left - 1#64 = 0#64
    · run_instr [go, zero, hl, last, wordAt, BitVec.add_assoc]
    · run_instr [go, zero, hl, last, wordAt, BitVec.add_assoc]
  refine ⟨_, .step one (.step two (.step three (.one four))), ?_⟩
  have keeps (pc) : Keeps s (go t x3 pc f) :=
    ⟨l.keeps.mem, l.keeps.v, fun r hr h0 h1 h8 h9 => by
      rw [← l.keeps.x r hr h0 h1 h8 h9]
      simp [go, x1, x2, x3, Ne.symm h0, Ne.symm h1, Ne.symm h8, Ne.symm h9]⟩
  have sum : (go t x3 (wordAt entry (if last then 6 else 2)) f).regs.x[8] =
      total s.mem a (i + 1) := by
    simp [go, x1, x2, x3, total, e, BitVec.add_comm]
  have count : left - 1#64 = .ofNat 64 (n - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [left, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  by_cases end_ : n = i + 1
  · have hl : last := by simp [last, count, end_]
    exact .inr ⟨keeps _, by simp [go, hl], by rw [sum, end_]⟩
  · have hl : ¬last := by
      intro z
      have := congrArg BitVec.toNat (count.symm.trans z)
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine .inl ⟨keeps _, by omega, by simp [go, hl], ?_, by simp [go, x3, count], sum⟩
    simp only [go, x1, x2, x3, p]
    simp [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]

theorem loop (h : Called s entry a n) :
    ∀ k i t, n - i ≤ k → Loop s t entry a n i → ∃ u, t.Steps u ∧ Done s u entry a n
  | 0, _, _, bound, l => absurd l.more (by omega)
  | k + 1, i, t, bound, l => by
    obtain ⟨u, run, l | d⟩ := again h l
    · obtain ⟨v, run', d⟩ := loop h k (i + 1) u (by omega) l
      exact ⟨v, run.trans run', d⟩
    · exact ⟨u, run, d⟩

/-- `sum(a, n)` returns to its caller with the sum in X0. It writes no memory, and no register but
X0, X1, X8, X9 and the flags, which a call may change under Arm's calling convention. -/
theorem sum_correct (h : Called s entry a n) :
    ∃ t, s.Steps t ∧ t.regs.pc = s.regs.x[30] ∧ t.regs.x[0] = total s.mem a n ∧ Keeps s t := by
  obtain ⟨u, run, d⟩ : ∃ u, s.Steps u ∧ Done s u entry a n := by
    obtain ⟨t, run, l | d⟩ := enter h
    · obtain ⟨u, run', d⟩ := loop h n 0 t (by omega) l
      exact ⟨u, run.trans run', d⟩
    · exact ⟨t, run, d⟩
  have loaded : CodeAt u.mem entry code := d.keeps.mem ▸ h.loaded
  let x := u.regs.x.set 0 (total s.mem a n)
  let u1 := go u x (wordAt entry 7) u.regs.flags
  have one : u.step = .ok u1 := by
    rw [step_code 6 (instr := .logicReg 1 1 0 0 8 0 31 0) loaded d.pc (by decide) (by decide)]
    run_instr [u1, x, go, d.pc, d.x8, wordAt, BitVec.add_assoc]
  have two : u1.step = .ok (go u x s.regs.x[30] u.regs.flags) := by
    rw [step_code (s := u1) 7 (instr := .branchReg 2 30) loaded rfl (by decide) (by decide)]
    have := d.keeps.x 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    run_instr [u1, x, go, this]
  refine ⟨_, run.trans (.step one (.one two)), rfl, by simp [go, x], d.keeps.mem, d.keeps.v, ?_⟩
  intro r hr h0 h1 h8 h9
  rw [← d.keeps.x r hr h0 h1 h8 h9]
  simp [go, x, Ne.symm h0]

end Arm64.Example
