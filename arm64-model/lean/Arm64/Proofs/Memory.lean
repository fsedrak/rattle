-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.State

/-! What a read sees of the writes before it. -/

public section
namespace Arm64.Memory

/-- `a` is none of the `n` bytes from `b`. -/
def Outside (a b : Addr) (n : Nat) : Prop := ∀ k, k < n → a ≠ b + BitVec.ofNat 64 k

theorem outside_succ {a b : Addr} {n : Nat} :
    Outside a b (n + 1) ↔ a ≠ b ∧ Outside a (b + 1#64) n := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc] at this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by omega)
      rwa [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc]

@[simp] theorem perm_write (m : Memory) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (m.write a n v).perm = m.perm := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => exact ih ..

@[simp] theorem allows_write (m : Memory) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (p : Perm → Bool) (b : Addr) (k : Nat) : (m.write a n v).allows p b k = m.allows p b k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [allows, perm_write, ih]

/-- A write changes no byte outside it. -/
theorem byte_write_outside {m : Memory} {a b : Addr} {n : Nat} {v : BitVec (8 * n)}
    (h : Outside b a n) : (m.write a n v).byte b = m.byte b := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h0, h⟩ := outside_succ.mp h
    simp only [write]
    rw [ih h]
    simp [setByte, h0]

theorem read_congr {m m' : Memory} {a : Addr} {n : Nat}
    (h : ∀ k, k < n → m.byte (a + BitVec.ofNat 64 k) = m'.byte (a + BitVec.ofNat 64 k)) :
    m.read a n = m'.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : m.byte a = m'.byte a := by simpa using h 0 (by omega)
    simp only [read, h0]
    rw [ih fun k hk => ?_]
    have := h (k + 1) (by omega)
    rwa [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc] at this

/-- A read sees nothing of a write to other bytes. -/
theorem read_write_apart {m : Memory} {a b : Addr} {n k : Nat} {v : BitVec (8 * n)}
    (h : ∀ i, i < k → Outside (b + BitVec.ofNat 64 i) a n) :
    (m.write a n v).read b k = m.read b k :=
  read_congr fun i hi => byte_write_outside (h i hi)

/-- A read of the bytes just written gives what was written. -/
theorem read_write_same {m : Memory} {a : Addr} {n : Nat} {v : BitVec (8 * n)} (small : n ≤ 2 ^ 64) :
    (m.write a n v).read a n = v := by
  induction n generalizing m a with
  | zero => exact (BitVec.eq_nil v).symm
  | succ n ih =>
    have apart : Outside a (a + 1#64) n := by
      intro k hk h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have := a.isLt
      omega
    simp only [read, write]
    rw [ih (by omega), byte_write_outside apart]
    simp only [setByte, if_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    split
    · next h => simp [h]
    · next h =>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 + (i - 8) = i by omega]
      simp only [show i - 8 < 8 * n by omega, decide_true, Bool.true_and]

/-- A read gives the number whose bytes are in memory. -/
theorem read_of_bytes {m : Memory} {a : Addr} {n : Nat} {v : BitVec (8 * n)}
    (h : ∀ k, k < n → m.byte (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8) :
    m.read a n = v := by
  induction n generalizing a with
  | zero => exact (BitVec.eq_nil v).symm
  | succ n ih =>
    have first : m.byte a = v.extractLsb' 0 8 := by simpa using h 0 (by omega)
    have rest : m.read (a + 1#64) n = (v >>> 8).setWidth (8 * n) := by
      refine ih fun k hk => ?_
      have := h (k + 1) (by omega)
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc] at this
      rw [this]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 * (k + 1) + i = 8 + (8 * k + i) by omega]
      simp [show 8 * k + i < 8 * n by omega]
    simp only [read, first, rest]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append]
    split
    · next h => simp [h]
    · next h =>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 + (i - 8) = i by omega]
      simp only [show i - 8 < 8 * n by omega, decide_true, Bool.true_and]

/-- `allows` from the right of each byte. -/
theorem allows_of {m : Memory} {p : Perm → Bool} {a : Addr} {n : Nat}
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allows p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [allows, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rwa [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), ← BitVec.add_assoc] at this

end Arm64.Memory
