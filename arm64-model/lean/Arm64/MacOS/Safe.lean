-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.Process
public import Arm64.Proofs.Run

/-! How to prove `Correct`: follow the program from its start, for every choice, to its end. -/

@[expose] public section
namespace Arm64.MacOS

abbrev Post := Status → List Event → Prop

/-- Whatever is chosen, `p` ends within so many steps and never leaves the model. At the end `post`
holds of its status and of all events, of which `before` are past. -/
def Safe (post : Post) : Nat → Process → List Event → Prop
  | 0, p, before => p.status ≠ .running ∧ post p.status before
  | n + 1, p, before =>
    (p.status ≠ .running ∧ post p.status before) ∨
      (∃ c r, p.step c = some r) ∧
        ∀ c e q, p.step c = some (e, q) → Safe post n q (before ++ e)

theorem step_none {p : Process} (ended : p.status ≠ .running) (c : Choice) : p.step c = none := by
  unfold Process.step
  split <;> simp_all

variable {post : Post}

theorem Safe.done {n : Nat} {p : Process} {before : List Event} (ended : p.status ≠ .running)
    (h : post p.status before) : Safe post n p before := by
  cases n with
  | zero => exact ⟨ended, h⟩
  | succ n => exact .inl ⟨ended, h⟩

theorem Safe.more {n k : Nat} {p : Process} {before : List Event} (h : Safe post n p before)
    (le : n ≤ k) : Safe post k p before := by
  induction n generalizing k p before with
  | zero => exact .done h.1 h.2
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases h with h | ⟨can, next⟩
    · exact .done h.1 h.2
    · exact .inr ⟨can, fun c e q s => ih (next c e q s) (by omega)⟩

/-- What `Safe` says of a run. -/
theorem Safe.run {n k : Nat} {p q : Process} {before es : List Event} (h : Safe post n p before)
    (r : p.Runs k es q) : k ≤ n ∧ Safe post (n - k) q (before ++ es) := by
  induction r generalizing n before with
  | refl p => exact ⟨Nat.zero_le n, by simpa using h⟩
  | @step p q r c k e es first _ ih =>
    have running : ¬p.status ≠ .running := fun ended => by simp [step_none ended c] at first
    cases n with
    | zero => exact absurd h.1 running
    | succ n =>
      rcases h with h | ⟨_, next⟩
      · exact absurd h.1 running
      · obtain ⟨le, safe⟩ := ih (next c e q first)
        refine ⟨by omega, ?_⟩
        rw [show n + 1 - (k + 1) = n - k by omega, ← List.append_assoc]
        exact safe

theorem correct_of_safe {post : Inputs → Post} {f : File} (loadable : (parse f).isSome) (n : Nat)
    (h : ∀ image slide inputs p, Started f image slide inputs p → Safe (post inputs) n p []) :
    Correct f post where
  loadable := loadable
  goesOn start run going := by
    have safe := ((h _ _ _ _ start).run run).2
    revert safe
    generalize n - _ = left
    intro safe
    cases left with
    | zero => exact absurd going safe.1
    | succ _ =>
      rcases safe with safe | ⟨can, _⟩
      · exact absurd going safe.1
      · exact can
  ends start := ⟨n, fun _ _ _ run => ((h _ _ _ _ start).run run).1⟩
  result start run ended := by
    have safe := ((h _ _ _ _ start).run run).2
    revert safe
    generalize n - _ = left
    intro safe
    cases left with
    | zero => simpa using safe.2
    | succ _ =>
      rcases safe with safe | ⟨⟨c, r, can⟩, _⟩
      · simpa using safe.2
      · simp [step_none ended c] at can

/-! ## Rules for one step -/

/-- An instruction. X18 may be anything after it. -/
theorem Safe.instr {n : Nat} {s : Machine} {before : List Event}
    (h : match s.step with
      | .ok t => ∀ v, Safe post n ⟨withX18 t v, .running⟩ before
      | .error _ => False) : Safe post (n + 1) ⟨s, .running⟩ before := by
  cases e : s.step with
  | error _ => simp [e] at h
  | ok t =>
    simp only [e] at h
    refine .inr ⟨⟨{}, _, by simp only [Process.step, e]; rfl⟩, fun c es q step => ?_⟩
    simp only [Process.step, e, Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    simpa using h c.x18

/-- The instruction at word `i` of loaded code. -/
theorem Safe.at {n : Nat} {s : Machine} {before : List Event} {entry : Addr}
    {code : List (BitVec 32)} (i : Nat) {instr : Instr} (loaded : CodeAt s.mem entry code)
    (pc : s.regs.pc = wordAt entry i) (inside : i < code.length)
    (known : decode code[i] = some instr)
    (h : match s.run instr with
      | .ok t => ∀ v, Safe post n ⟨withX18 t v, .running⟩ before
      | .error _ => False) : Safe post (n + 1) ⟨s, .running⟩ before :=
  .instr (by rwa [step_code i loaded pc inside known])

/-- An SVC at word `i` of loaded code stops the machine for the kernel. -/
theorem step_svc {s : Machine} {entry : Addr} {code : List (BitVec 32)} (i : Nat)
    (loaded : CodeAt s.mem entry code) (pc : s.regs.pc = wordAt entry i) (inside : i < code.length)
    (known : decode code[i] = some (.svc 0x80)) : s.step = .error (.exit (.svc 0x80#16)) :=
  step_code i loaded pc inside known

theorem Safe.exit {n : Nat} {s : Machine} {before : List Event}
    (call : s.step = .error (.exit (.svc 0x80#16))) (number : s.regs.x[16] = 1#64)
    (h : post (.exited (s.regs.x[0].setWidth 8)) before) :
    Safe post (n + 1) ⟨s, .running⟩ before := by
  have step (c : Choice) : Process.step ⟨s, .running⟩ c =
      some ([], ⟨s, .exited (s.regs.x[0].setWidth 8)⟩) := by
    simp only [Process.step, call, number, if_true]
  refine .inr ⟨⟨{}, _, step _⟩, fun c es q h' => ?_⟩
  rw [step, Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact .done (by simp) (by simpa using h)

/-- A `BRK #1` at word `i` of loaded code stops the machine for the kernel. -/
theorem step_brk {s : Machine} {entry : Addr} {code : List (BitVec 32)} (i : Nat)
    (loaded : CodeAt s.mem entry code) (pc : s.regs.pc = wordAt entry i) (inside : i < code.length)
    (known : decode code[i] = some (.brk 1)) : s.step = .error (.exit (.brk 1#16)) :=
  step_code i loaded pc inside known

theorem Safe.trap {n : Nat} {s : Machine} {before : List Event}
    (stop : s.step = .error (.exit (.brk 1#16))) (h : post .trapped before) :
    Safe post (n + 1) ⟨s, .running⟩ before := by
  have step (c : Choice) : Process.step ⟨s, .running⟩ c = some ([], ⟨s, .trapped⟩) := by
    simp only [Process.step, stop]
  refine .inr ⟨⟨{}, _, step _⟩, fun c es q h' => ?_⟩
  rw [step, Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact .done (by simp) (by simpa using h)

/-- A write of `n` bytes, of which any number may be out when it returns, fails or is the end. -/
theorem Safe.write {k n : Nat} {s : Machine} {before : List Event}
    (call : s.step = .error (.exit (.svc 0x80#16))) (number : s.regs.x[16] = 4#64)
    (size : s.regs.x[2] = .ofNat 64 n) (small : n < 2 ^ 31) (low : s.regs.x[1].toNat + n ≤ 2 ^ 47)
    (readable : s.mem.allows (·.read) s.regs.x[1] n = true)
    (h : ∀ sent, sent ≤ n →
      let out := before ++ [.wrote (s.regs.x[0].setWidth 32) (bytesAt s.mem s.regs.x[1] sent)]
      (∀ c, Safe post k ⟨returned s c (.ofNat 64 sent) false, .running⟩ out) ∧
      (∀ c errno, errno ≠ 0 → errno.toNat < 4096 →
        Safe post k ⟨returned s c errno true, .running⟩ out) ∧ post .killed out) :
    Safe post (k + 1) ⟨s, .running⟩ before := by
  have four : ¬(4#64 = 1#64) := by decide
  have count : s.regs.x[2].toNat = n := by
    rw [size, BitVec.toNat_ofNat]
    omega
  refine .inr ⟨⟨{}, ?_⟩, fun c es q step => ?_⟩
  · simp [Process.step, call, number, MacOS.write, count, small, low, readable, guard]
  · simp only [Process.step, call, number, four, if_true, if_false, MacOS.write, count] at step
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨_, _, _, le, step⟩ := step
    have le : c.sent ≤ n := by
      simp only [guard] at le
      split at le <;> simp_all
    obtain ⟨done, fails, kills⟩ := h c.sent le
    split at step
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      exact done c
    · simp only [Option.bind_eq_some_iff] at step
      obtain ⟨_, errno, step⟩ := step
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      simp only [guard] at errno
      split at errno
      · next h => exact fails c _ h.1 h.2
      · simp at errno
    · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      exact .done (by simp) kills

/-- A call of `Calls.lean`, which may put anything into memory where it says. -/
theorem Safe.call {k : Nat} {s : Machine} {before : List Event} {call : Call}
    (stop : s.step = .error (.exit (.svc 0x80#16)))
    (known : callOf s.regs.x[16].toNat = some call) (other : s.regs.x[16] ≠ 1#64 ∧ s.regs.x[16] ≠ 4#64)
    (may : readable s call = true)
    (some_way : ∃ got answer, fits s got call.fills = true ∧ answers got answer call.fills = true)
    (h : ∀ (c : Choice) x0 failed, fits s c.got call.fills = true →
      (if failed then x0 ≠ 0 ∧ x0.toNat < 4096 else answers c.got x0 call.fills = true) →
      Safe post k ⟨returned { s with mem := filled s c.got call.fills } c x0 failed, .running⟩
        (before ++ [.asked call.number ((List.range call.count).map (argument s)) (taken s call) c.got
          x0 failed])) :
    Safe post (k + 1) ⟨s, .running⟩ before := by
  have step (c : Choice) : Process.step ⟨s, .running⟩ c = ask s c call := by
    simp only [Process.step, stop, other.1, other.2, if_false, known, Option.bind_some]
  obtain ⟨got, answer, fit, right⟩ := some_way
  refine .inr ⟨⟨{ got, answer }, ?_⟩, fun c es q taken => ?_⟩
  · simp [step, ask, may, fit, right, guard]
  · simp only [step, ask, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at taken
    obtain ⟨_, first, taken⟩ := taken
    split at first
    · next fine =>
      simp only [Bool.and_eq_true] at fine
      split at taken
      · simp only [Option.bind_eq_some_iff] at taken
        obtain ⟨_, second, taken⟩ := taken
        split at second
        · next right =>
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at taken
          obtain ⟨rfl, rfl⟩ := taken
          exact h c _ false fine.2 (by simpa using right)
        · simp at second
      · next errno _ =>
        simp only [Option.bind_eq_some_iff] at taken
        obtain ⟨_, second, taken⟩ := taken
        split at second
        · next right =>
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at taken
          obtain ⟨rfl, rfl⟩ := taken
          exact h c errno true fine.2 (by simpa using right)
        · simp at second
      · simp at taken
    · simp at first

end Arm64.MacOS
