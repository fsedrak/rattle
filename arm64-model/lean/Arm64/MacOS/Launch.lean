-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.Process

/-! A process in which a file has just started. It shows that `Started` can be met, and `arm64-run`
starts here. -/

@[expose] public section
namespace Arm64.MacOS

def stackTop : Nat := 0x160000000000

/-- No slide, empty registers, and nothing in memory but the image and a stack of zeros. -/
def launch (f : File) (image : Image) : Process where
  status := .running
  machine := {
    regs := ⟨(Vector.replicate 32 0#64).set 31 (.ofNat 64 stackTop), .replicate 32 0#128,
      .ofNat 64 image.entry, ⟨false, false, false, false⟩⟩
    mem := {
      byte := fun a => (image.byteAt f a.toNat).getD 0#8
      perm := fun a => match image.segmentAt a.toNat with
        | some s => s.perm
        | none =>
          if stackTop - stackBytes ≤ a.toNat ∧ a.toNat < stackTop then ⟨true, true, false⟩
          else ⟨false, false, false⟩ } }

theorem stackTop_bounds : 2 ^ 40 + stackBytes ≤ stackTop ∧ stackTop < 2 ^ 47 ∧ stackTop % 16 = 0 := by
  decide

/-- `launch` is a start that `Correct` is about. `parse` accepts no segment that ends higher. -/
theorem launch_started {f : File} {image : Image} (parsed : parse f = some image)
    (low : ∀ s ∈ image.segments, s.start + s.size ≤ 2 ^ 40) :
    Started f image 0#64 (launch f image) := by
  obtain ⟨above, below, aligned⟩ := stackTop_bounds
  have bytes : stackBytes = 65536 := rfl
  have inside {a : Nat} {s : Segment} (h : image.segmentAt a = some s) : a < 2 ^ 40 := by
    have mem := List.mem_of_find?_eq_some h
    have here := List.find?_some h
    simp only [decide_eq_true_eq] at here
    have := low s mem
    omega
  have same {a : Nat} (h : a < 2 ^ 40) : (0#64 + BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.zero_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have sp : (launch f image).machine.regs.x[31] = .ofNat 64 stackTop := by simp [launch]
  have top : (BitVec.ofNat 64 stackTop).toNat = stackTop := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have under {i : Nat} (h : i < stackBytes) :
      (BitVec.ofNat 64 stackTop - BitVec.ofNat 64 (i + 1)).toNat = stackTop - (i + 1) := by
    rw [BitVec.toNat_sub, top, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
    omega
  refine ⟨parsed, rfl, rfl, by decide, ⟨fun a s h => ?_, fun a b h => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [launch, same (inside h), h]
  · have : a < 2 ^ 40 := by
      cases e : image.segmentAt a with
      | none => simp [Image.byteAt, e] at h
      | some s => exact inside e
    simp only [launch, same this, h, Option.getD_some]
  · simp [launch]
  · rw [sp, top]
    exact aligned
  · rw [sp, top]
    omega
  · intro i hi
    rw [sp]
    simp only [launch, under hi]
    cases e : image.segmentAt (stackTop - (i + 1)) with
    | some s =>
      have := inside e
      omega
    | none => simp only [show stackTop - stackBytes ≤ stackTop - (i + 1) ∧
        stackTop - (i + 1) < stackTop by omega, and_self, if_true]
  · intro i a hi h e
    obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp h
    rw [sp] at e
    have := congrArg BitVec.toNat e
    rw [under hi, same (inside h)] at this
    have := inside h
    omega

end Arm64.MacOS
