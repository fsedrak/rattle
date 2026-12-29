-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Example.Hello
import Example.Sum

/-! The build fails here if the assumptions of the example cannot be met, if the model does not run
it, or if a theorem rests on more than Lean's standard axioms. -/

namespace Arm64.Example

/-- `sum` at 0x1000 and the array 3, 5, 7, 11 at 0x2000. The caller goes on at 0x4000. -/
def called : Machine where
  regs := ⟨((Vector.replicate 32 0#64).set 0 0x2000#64 |>.set 1 4#64 |>.set 30 0x4000#64),
    .replicate 32 0#128, 0x1000#64, ⟨false, false, false, false⟩⟩
  mem := {
    byte := fun a =>
      if a.toNat < 0x2000 then
        ((code.getD ((a.toNat - 0x1000) / 4) 0#32) >>> (8 * (a.toNat % 4))).setWidth 8
      else if a.toNat % 8 = 0 then [3#8, 5#8, 7#8, 11#8].getD ((a.toNat - 0x2000) / 8) 0#8 else 0#8
    perm := fun a =>
      if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1020 then ⟨true, false, true⟩
      else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2020 then ⟨true, false, false⟩
      else ⟨false, false, false⟩ }

theorem called_ok : Called called 0x1000#64 0x2000#64 4 where
  loaded := by
    refine ⟨by decide, by decide, ?_⟩
    decide +kernel
  pc := rfl
  x0 := rfl
  x1 := rfl
  fits := by decide
  readable := by decide +kernel

/-- The model runs the code to its end, where it may not fetch from the caller. -/
theorem runs : (fun r : Machine × Option Stop × Nat =>
    (r.1.regs.x[0], r.1.regs.pc, r.2.1)) (called.runFor 100) =
      (26#64, 0x4000#64, some .fetchAbort) := by
  decide +kernel

/-- `hello_correct` speaks of something: the file can be started, and it takes at least one step. -/
theorem hello_starts : ∃ inputs p, MacOS.Started helloFile image 0#64 inputs p ∧ ∃ r, p.step {} = some r := by
  have start := MacOS.launch_started (arguments := [[104#8]]) (variables := [[65#8, 61#8]]) parsed
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  obtain ⟨c, r, can⟩ := hello_correct.goesOn start (.refl _) rfl
  refine ⟨_, _, start, ?_⟩
  revert can
  generalize e : (MacOS.launch helloFile image [[104#8]] [[65#8, 61#8]]).machine.step = result
  have first : (MacOS.launch helloFile image [[104#8]] [[65#8, 61#8]]).machine.step.toBool = true := by decide +kernel
  intro _
  cases result with
  | error _ =>
    rw [e] at first
    cases first
  | ok t => exact ⟨_, by simp only [MacOS.Process.step, e, start.running]; rfl⟩

/-- info: 'Arm64.Example.hello_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hello_correct
/-- info: 'Arm64.Example.hello_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hello_starts
/-- info: 'Arm64.Example.sum_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_correct
/-- info: 'Arm64.Example.called_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms called_ok
/-- info: 'Arm64.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encode_decode
/-- info: 'Arm64.decode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decode_injective
/-- info: 'Arm64.Memory.read_write_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Memory.read_write_same
/-- info: 'Arm64.Memory.read_write_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Memory.read_write_apart

end Arm64.Example
