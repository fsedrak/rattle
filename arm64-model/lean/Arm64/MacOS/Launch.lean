-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.Process
import Arm64.Proofs.Memory

/-! A process in which a file has just started. It shows that `Started` can be met, and `arm64-run`
starts here. -/

@[expose] public section
namespace Arm64.MacOS

def stackTop : Nat := 0x160000000000

/-- The addresses of these texts, which are one after another from `start` on, and then a zero -/
def addresses (start : Nat) : List (List (BitVec 8)) → List Nat
  | [] => [0]
  | text :: rest => start :: addresses (start + (text.length + 1)) rest

/-- How many bytes these texts have, each with a zero after it -/
def textBytes : List (List (BitVec 8)) → Nat
  | [] => 0
  | text :: rest => text.length + 1 + textBytes rest

def eightBytes (n : Nat) : List (BitVec 8) := (List.range 8).map fun k => .ofNat 8 (n / 256 ^ k)

/-- Where the texts start: after the two tables with their addresses -/
def textStart (arguments variables : List (List (BitVec 8))) : Nat :=
  stackTop + 8 * (arguments.length + 1) + 8 * (variables.length + 1)

/-- What is at SP and after it: the table of the arguments, that of the variables, and the texts -/
def inputBytes (arguments variables : List (List (BitVec 8))) : List (BitVec 8) :=
  let start := textStart arguments variables
  (addresses start arguments).flatMap eightBytes ++
    ((addresses (start + textBytes arguments) variables).flatMap eightBytes ++
      (arguments.flatMap (· ++ [0#8]) ++ variables.flatMap (· ++ [0#8])))

/-- No slide, and nothing in the registers and memory but the image, a stack of zeros, and these
arguments and variables -/
def launch (f : File) (image : Image) (arguments variables : List (List (BitVec 8)) := []) : Process where
  status := .running
  machine := {
    regs := ⟨(((Vector.replicate 32 0#64).set 31 (.ofNat 64 stackTop)).set 0 (.ofNat 64 arguments.length)
        |>.set 1 (.ofNat 64 stackTop)).set 2 (.ofNat 64 (stackTop + 8 * (arguments.length + 1))),
      .replicate 32 0#128, .ofNat 64 image.entry, ⟨false, false, false, false⟩⟩
    mem := {
      byte := fun a =>
        if stackTop ≤ a.toNat then (inputBytes arguments variables).getD (a.toNat - stackTop) 0#8
        else (image.byteAt f a.toNat).getD 0#8
      perm := fun a => match image.segmentAt a.toNat with
        | some s => s.perm
        | none =>
          if stackTop - stackBytes ≤ a.toNat ∧
              a.toNat < stackTop + (inputBytes arguments variables).length then ⟨true, true, false⟩
          else ⟨false, false, false⟩ } }

theorem stackTop_bounds : 2 ^ 40 + stackBytes ≤ stackTop ∧ stackTop + 2 ^ 40 < 2 ^ 47 ∧
    stackTop % 16 = 0 := by
  decide

/-! ## The bytes of the inputs -/

theorem addresses_length (start : Nat) (texts : List (List (BitVec 8))) :
    (addresses start texts).length = texts.length + 1 := by
  induction texts generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [addresses, ih]

theorem eights_length (l : List Nat) : (l.flatMap eightBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [eightBytes, List.length_map, List.length_range]
    omega

theorem texts_length (texts : List (List (BitVec 8))) :
    (texts.flatMap (· ++ [0#8])).length = textBytes texts := by
  induction texts with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, ih, textBytes, List.length_cons, List.length_nil]

theorem eights_at (l : List Nat) (i k : Nat) (hi : i < l.length) (hk : k < 8) :
    (l.flatMap eightBytes).getD (8 * i + k) 0#8 = .ofNat 8 (l[i] / 256 ^ k) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons n l ih =>
    have eight : (eightBytes n).length = 8 := by simp [eightBytes]
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      simp [eightBytes, hk]
    | succ i =>
      have := ih i (by simpa using hi)
      simp only [List.flatMap_cons, List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by omega), eight, show 8 * (i + 1) + k - 8 = 8 * i + k by omega, this]
      simp

/-- Text `i` is where its address says. -/
theorem text_at (texts : List (List (BitVec 8))) (start i : Nat) (text : List (BitVec 8))
    (h : texts[i]? = some text) : ∃ offset, (addresses start texts)[i]? = some (start + offset) ∧
      offset + text.length < textBytes texts ∧
      (∀ k b, text[k]? = some b → (texts.flatMap (· ++ [0#8]))[offset + k]? = some b) ∧
      (texts.flatMap (· ++ [0#8]))[offset + text.length]? = some 0#8 := by
  induction texts generalizing start i with
  | nil => simp at h
  | cons t texts ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨0, by simp [addresses], by simp only [textBytes]; omega, fun k b hb => ?_, ?_⟩
      · have less : k < t.length := (List.getElem?_eq_some_iff.mp hb).1
        simp only [List.flatMap_cons, List.append_assoc, Nat.zero_add]
        rwa [List.getElem?_append_left less]
      · simp
    | succ i =>
      obtain ⟨offset, address, less, bytes, last⟩ := ih (start + (t.length + 1)) i (by simpa using h)
      have over (k : Nat) : ((t :: texts).flatMap (· ++ [0#8]))[t.length + 1 + offset + k]? =
          (texts.flatMap (· ++ [0#8]))[offset + k]? := by
        simp only [List.flatMap_cons]
        rw [List.getElem?_append_right (by simp; omega)]
        congr 1
        simp
        omega
      refine ⟨t.length + 1 + offset, ?_, by simp only [textBytes]; omega, fun k b hb => ?_, ?_⟩
      · simp only [addresses, List.getElem?_cons_succ, address, Nat.add_assoc]
      · rw [over, bytes k b hb]
      · rw [over, last]

theorem last_address (start : Nat) (texts : List (List (BitVec 8))) :
    (addresses start texts)[texts.length]? = some 0 := by
  induction texts generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [addresses, ih]

/-- A table and its texts in memory from `stackTop` on -/
theorem table_of {m : Memory} {texts : List (List (BitVec 8))} {bytes : List (BitVec 8)}
    {before between after : List (BitVec 8)} {start : Nat}
    (whole : bytes = before ++ ((addresses start texts).flatMap eightBytes ++
      (between ++ (texts.flatMap (· ++ [0#8]) ++ after))))
    (is_start : start = stackTop + before.length + 8 * (texts.length + 1) + between.length)
    (has : ∀ a, stackTop ≤ a → a < stackTop + bytes.length → m.byte (.ofNat 64 a) = bytes.getD (a - stackTop) 0#8)
    (small : bytes.length < 2 ^ 40) (no_zero : ∀ text ∈ texts, 0#8 ∉ text) :
    Table m stackTop (stackTop + bytes.length) (stackTop + before.length) texts := by
  have top := stackTop_bounds.2.1
  have size : bytes.length = before.length + (8 * (texts.length + 1) + (between.length +
      (textBytes texts + after.length))) := by
    simp only [whole, List.length_append, eights_length, addresses_length, texts_length]
  have word (i n : Nat) (h : (addresses start texts)[i]? = some n) :
      m.read (.ofNat 64 (stackTop + before.length + 8 * i)) 8 = .ofNat 64 n := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have less := addresses_length start texts ▸ hi
    refine Memory.read_of_bytes fun k hk => ?_
    rw [← BitVec.ofNat_add, has _ (by omega) (by omega), whole, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_append_left (by rw [eights_length]; omega),
      show stackTop + before.length + 8 * i + k - stackTop - before.length = 8 * i + k by omega,
      ← List.getD_eq_getElem?_getD, eights_at _ _ _ hi hk]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]
    rw [show (2 : Nat) ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))).symm
  have text_byte (o : Nat) (b : BitVec 8) (h : (texts.flatMap (· ++ [0#8]))[o]? = some b) :
      m.byte (.ofNat 64 (start + o)) = b := by
    have less := texts_length texts ▸ (List.getElem?_eq_some_iff.mp h).1
    rw [has _ (by omega) (by omega), whole, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega),
      List.getElem?_append_right (by rw [eights_length, addresses_length]; omega),
      List.getElem?_append_right (by rw [eights_length, addresses_length]; omega),
      List.getElem?_append_left (by rw [eights_length, addresses_length, texts_length]; omega)]
    rw [eights_length, addresses_length, show start + o - stackTop - before.length -
      8 * (texts.length + 1) - between.length = o by omega, h]
    rfl
  refine ⟨⟨by omega, by omega⟩, fun i text h => ?_, word _ _ (last_address start texts)⟩
  obtain ⟨offset, address, less, bytes', last⟩ := text_at texts start i text h
  refine ⟨start + offset, word _ _ address, by omega, by omega, fun k b hb => ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.add_assoc]
    exact text_byte _ _ (bytes' k b hb)
  · rintro rfl
    exact no_zero text (List.mem_of_getElem? h) (List.mem_of_getElem? hb)
  · rw [Nat.add_assoc]
    exact text_byte _ _ last

/-- `launch` is a start that `Correct` is about, for all arguments and variables of less than 2^40
bytes. `parse` accepts no segment that ends higher. -/
theorem launch_started {f : File} {image : Image} {arguments variables : List (List (BitVec 8))}
    (parsed : parse f = some image) (low : ∀ s ∈ image.segments, s.start + s.size ≤ 2 ^ 40)
    (small : (inputBytes arguments variables).length < 2 ^ 40) (few : arguments.length < 2 ^ 31)
    (no_zero : ∀ text ∈ arguments ++ variables, 0#8 ∉ text) :
    Started f image 0#64 ⟨arguments, variables, (inputBytes arguments variables).length⟩
      (launch f image arguments variables) := by
  obtain ⟨above, below, aligned⟩ := stackTop_bounds
  have bytes : stackBytes = 65536 := rfl
  have size : (inputBytes arguments variables).length = 8 * (arguments.length + 1) +
      (8 * (variables.length + 1) + (textBytes arguments + textBytes variables)) := by
    simp only [inputBytes, List.length_append, eights_length, addresses_length, texts_length]
  have inside {a : Nat} {s : Segment} (h : image.segmentAt a = some s) : a < 2 ^ 40 := by
    have mem := List.mem_of_find?_eq_some h
    have here := List.find?_some h
    simp only [decide_eq_true_eq] at here
    have := low s mem
    omega
  have same {a : Nat} (h : a < 2 ^ 40) : (0#64 + BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.zero_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have number {a : Nat} (h : a < 2 ^ 47) : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have top : (BitVec.ofNat 64 stackTop).toNat = stackTop := by decide
  have sp : (launch f image arguments variables).machine.regs.x[31] = .ofNat 64 stackTop := by
    simp [launch]
  have under {i : Nat} (h : i < stackBytes) :
      (BitVec.ofNat 64 stackTop - BitVec.ofNat 64 (i + 1)).toNat = stackTop - (i + 1) := by
    rw [BitVec.toNat_sub, top, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
    omega
  have outside {a : Nat} (h : 2 ^ 40 ≤ a) : image.segmentAt a = none := by
    cases e : image.segmentAt a with
    | none => rfl
    | some s => exact absurd (inside e) (by omega)
  have has (a : Nat) (h : stackTop ≤ a) (h' : a < stackTop + (inputBytes arguments variables).length) :
      (launch f image arguments variables).machine.mem.byte (.ofNat 64 a) =
        (inputBytes arguments variables).getD (a - stackTop) 0#8 := by
    simp only [launch, number (show a < 2 ^ 47 by omega), h, if_true]
  have x1 : (launch f image arguments variables).machine.regs.x[1].toNat = stackTop := by
    simp only [launch, Vector.getElem_set]
    exact top
  have x2 : (launch f image arguments variables).machine.regs.x[2].toNat =
      stackTop + 8 * (arguments.length + 1) := by
    simp only [launch, Vector.getElem_set]
    exact number (show stackTop + 8 * (arguments.length + 1) < 2 ^ 47 by omega)
  refine {
    parsed, running := rfl, slideAligned := rfl, slideLow := by decide
    loaded := ⟨fun a s h => ?_, fun a b h => ?_⟩
    pc := by simp [launch], stackAligned := ?_, stackLow := ?_, stack := ?_, apart := ?_
    roomLow := ?_, room := ?_, roomApart := ?_, few
    count := ?_, arguments := ?_, variables := ?_ }
  · simp only [launch, same (inside h), h]
  · have less : a < 2 ^ 40 := by
      cases e : image.segmentAt a with
      | none => simp [Image.byteAt, e] at h
      | some s => exact inside e
    simp only [launch, same less, h, Option.getD_some, show ¬stackTop ≤ a by omega, if_false]
  · rw [sp, top]
    exact aligned
  · rw [sp, top]
    omega
  · intro i hi
    rw [sp]
    simp only [launch, under hi, outside (show 2 ^ 40 ≤ stackTop - (i + 1) by omega),
      show stackTop - stackBytes ≤ stackTop - (i + 1) ∧
        stackTop - (i + 1) < stackTop + (inputBytes arguments variables).length by omega,
      and_self, if_true]
  · intro i a hi h e
    obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp h
    rw [sp] at e
    have := congrArg BitVec.toNat e
    rw [under hi, same (inside h)] at this
    have := inside h
    omega
  · rw [sp, top]
    show stackTop + (inputBytes arguments variables).length < 2 ^ 47
    omega
  · intro i hi
    have hi : i < (inputBytes arguments variables).length := hi
    rw [sp, ← BitVec.ofNat_add]
    simp only [launch, number (show stackTop + i < 2 ^ 47 by omega),
      outside (show 2 ^ 40 ≤ stackTop + i by omega),
      show stackTop - stackBytes ≤ stackTop + i ∧
        stackTop + i < stackTop + (inputBytes arguments variables).length by omega,
      and_self, if_true]
  · intro i a hi h e
    have hi : i < (inputBytes arguments variables).length := hi
    obtain ⟨s, h⟩ := Option.isSome_iff_exists.mp h
    rw [sp, ← BitVec.ofNat_add] at e
    have := congrArg BitVec.toNat e
    rw [number (show stackTop + i < 2 ^ 47 by omega), same (inside h)] at this
    have := inside h
    omega
  · simp only [launch, Vector.getElem_set]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [sp, top, x1]
    exact table_of (before := []) (between := (addresses (textStart arguments variables +
        textBytes arguments) variables).flatMap eightBytes)
      (after := variables.flatMap (· ++ [0#8])) (start := textStart arguments variables) rfl
      (by simp only [textStart, eights_length, addresses_length, List.length_nil, Nat.add_zero]) has small
      (fun text h => no_zero text (by simp [h]))
  · rw [sp, top, x2]
    have := table_of (m := (launch f image arguments variables).machine.mem) (texts := variables)
      (before := (addresses (textStart arguments variables) arguments).flatMap eightBytes)
      (between := arguments.flatMap (· ++ [0#8])) (after := [])
      (start := textStart arguments variables + textBytes arguments)
      (bytes := inputBytes arguments variables) (by simp [inputBytes])
      (by simp only [textStart, eights_length, addresses_length, texts_length]) has small
      (fun text h => no_zero text (by simp [h]))
    simpa only [eights_length, addresses_length] using this

end Arm64.MacOS
