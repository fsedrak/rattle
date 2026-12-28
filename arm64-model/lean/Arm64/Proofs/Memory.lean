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

end Arm64.Memory
