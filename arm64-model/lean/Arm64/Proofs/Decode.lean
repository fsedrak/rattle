-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Decode

/-! Decoding loses nothing: the word of the instruction that a word decodes to is that word. So no two
words decode to the same instruction, and no bit that the model ignores goes unnoticed. -/

public section
namespace Arm64

private theorem next {c : Bool} {a i : Instr} {r : Option Instr} {w : BitVec 32}
    (yes : c = true → encode a = w) (no : r = some i → encode i = w) :
    (if c then some a else r) = some i → encode i = w := by
  intro h
  cases c
  · exact no h
  · obtain rfl := Option.some.inj h
    exact yes rfl

private theorem all32 {p : Nat → Prop}
    (h : p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧
      p 14 ∧ p 15 ∧ p 16 ∧ p 17 ∧ p 18 ∧ p 19 ∧ p 20 ∧ p 21 ∧ p 22 ∧ p 23 ∧ p 24 ∧ p 25 ∧ p 26 ∧
      p 27 ∧ p 28 ∧ p 29 ∧ p 30 ∧ p 31) : ∀ k, k < 32 → p k := by
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _
  | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp_all only []
  | k + 32, hk => exact absurd hk (by omega)

/-- `v` is `w` if they have the same bits, given what the fixed bits of `w` are. -/
private theorem byBits {v w mask value : BitVec 32} (h : (w &&& mask == value) = true)
    (bits : ∀ k, k < 32 → (w.getLsbD k && mask.getLsbD k) = value.getLsbD k →
      v.getLsbD k = w.getLsbD k) : v = w :=
  BitVec.eq_of_getLsbD_eq fun k hk =>
    bits k hk (by rw [← BitVec.getLsbD_and, eq_of_beq h])

local macro "compare_bits" k:ident : tactic => `(tactic| (
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  revert $k
  refine all32 ?_
  simp -decide [-BitVec.getLsbD_eq_getElem]))

theorem encode_classify {w : BitVec 32} {i : Instr} : classify w = some i → encode i = w := by
  dsimp only [classify]
  repeat
    refine next (fun hc => ?_) ?_
    · first
        | (refine byBits hc fun k hk => ?_
           compare_bits k)
        | (rw [Bool.and_eq_true] at hc
           have sf : w.getLsbD 31 = w.getLsbD 22 := by
             simpa [-BitVec.getLsbD_eq_getElem] using
               congrArg (·.getLsbD 0) (eq_of_beq hc.2).symm
           refine byBits hc.1 fun k hk => ?_
           compare_bits k
           exact sf)
  exact nofun

theorem encode_decode {w : BitVec 32} {i : Instr} (h : decode w = some i) : encode i = w :=
  encode_classify (Option.filter_eq_some_iff.mp h).1

theorem decode_injective {v w : BitVec 32} {i : Instr} (hv : decode v = some i)
    (hw : decode w = some i) : v = w :=
  (encode_decode hv).symm.trans (encode_decode hw)

theorem valid_of_decode {w : BitVec 32} {i : Instr} (h : decode w = some i) : i.valid = true :=
  (Option.filter_eq_some_iff.mp h).2

end Arm64
