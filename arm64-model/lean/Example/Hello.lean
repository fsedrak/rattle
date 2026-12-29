-- SPDX-License-Identifier: Apache-2.0
import Arm64.MacOS.Launch
import Arm64.MacOS.Safe
import Example.HelloFile

/-! A whole program, from the bytes of its file to its exit. `helloFile` is the Mach-O executable
that Apple clang 21 makes of `../example/hello.c` with -Os. It prints a text and exits with 0. If a
write fails it exits with 1, having printed only a beginning of the text, which is also all that is
out if the process is killed because nobody reads. It always ends. -/

namespace Arm64.Example
open MacOS

def text : List (BitVec 8) :=
  "Hello from a proved arm64 program!\n".toList.map fun c => .ofNat 8 c.toNat

/-- The events are writes to standard output, `out` in all. -/
def Printed (es : List Event) (out : List (BitVec 8)) : Prop :=
  (∀ e ∈ es, ∃ bytes, e = .wrote 1#32 bytes) ∧ es.flatMap (·.bytes) = out

def helloPost (status : Status) (es : List Event) : Prop :=
  ∃ out, Printed es out ∧
    match status with
    | .exited code => code = 0#8 ∧ out = text ∨ code = 1#8 ∧ out <+: text
    | .killed => out <+: text
    | .trapped | .running => False

/-! ## The file -/

def image : Image where
  segments := [⟨0x100000000, 0x4000, 0, 0x4000, ⟨true, false, true⟩⟩,
    ⟨0x100004000, 0x4000, 0x4000, 488, ⟨true, false, false⟩⟩]
  entry := 0x100000378

def main : List (BitVec 32) := [
  0x90000008#32,  --  0 adrp  x8, text
  0x910F3108#32,  --  1 add   x8, x8, text
  0x52800462#32,  --  2 mov   w2, #35
  0x52800090#32,  --  3 mov   w16, #4
  0x52800020#32,  --  4 mov   w0, #1
  0xAA0803E1#32,  --  5 mov   x1, x8
  0xD4001001#32,  --  6 svc   #0x80
  0xDA9F3000#32,  --  7 csinv x0, x0, xzr, lo
  0xF100001F#32,  --  8 cmp   x0, #0
  0x5400010D#32,  --  9 b.le  17
  0x8B000108#32,  -- 10 add   x8, x8, x0
  0xEB000042#32,  -- 11 subs  x2, x2, x0
  0x54FFFEE1#32,  -- 12 b.ne  3
  0xD2800000#32,  -- 13 mov   x0, #0
  0x52800030#32,  -- 14 mov   w16, #1
  0xD4001001#32,  -- 15 svc   #0x80
  0xD4200020#32,  -- 16 brk   #1
  0x52800020#32,  -- 17 mov   w0, #1
  0x52800030#32,  -- 18 mov   w16, #1
  0xD4001001#32]  -- 19 svc   #0x80

theorem parsed : parse helloFile = some image := by decide +kernel

/-- What of the image the proof needs, at addresses before the slide. -/
theorem in_file :
    (∀ i, i < 20 → ∀ k, k < 4 → image.byteAt helloFile (0x100000378 + 4 * i + k) =
      some ((main.getD i 0).extractLsb' (8 * k) 8)) ∧
    (∀ i, i < 35 → image.byteAt helloFile (0x1000003CC + i) = some (text.getD i 0)) := by
  decide +kernel

theorem length : text.length = 35 := by decide +kernel

theorem in_text (a : Nat) (h : 0x100000000 ≤ a ∧ a < 0x100004000) :
    image.segmentAt a = some ⟨0x100000000, 0x4000, 0, 0x4000, ⟨true, false, true⟩⟩ := by
  simp only [Image.segmentAt, image, List.find?_cons]
  rw [decide_eq_true (by omega)]

variable {slide : Addr} {m : Memory}

/-- Where `main` and the text are. -/
abbrev entry (slide : Addr) : Addr := slide + 0x100000378#64
abbrev textAt (slide : Addr) : Addr := slide + 0x1000003CC#64

-- The proofs below use only what `parsed`, `in_file`, `in_text` and `length` say of these.
attribute [local irreducible] helloFile image text

theorem perm_text (h : image.In helloFile slide m) (a : Nat)
    (inside : 0x100000000 ≤ a ∧ a < 0x100004000) :
    m.perm (slide + .ofNat 64 a) = ⟨true, false, true⟩ := h.perm a _ (in_text a inside)

/-- An address in the image, which is below the end of user memory. -/
theorem toNat_slide (low : slide.toNat < 2 ^ 46) (a : Nat) (h : a < 2 ^ 40) :
    (slide + .ofNat 64 a).toNat = slide.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem code_loaded (h : image.In helloFile slide m) (aligned : slide.toNat % pageBytes = 0)
    (low : slide.toNat < 2 ^ 46) : CodeAt m (entry slide) main := by
  have start : (entry slide).toNat = slide.toNat + 0x100000378 :=
    toNat_slide low 0x100000378 (by decide)
  refine ⟨by simp only [pageBytes] at aligned; omega, by simp only [start, main, List.length]; omega,
    fun i hi => ?_⟩
  have hi : i < 20 := hi
  have at_ (k : Nat) : wordAt (entry slide) i + .ofNat 64 k =
      slide + .ofNat 64 (0x100000378 + 4 * i + k) := by
    simp only [wordAt, entry, BitVec.ofNat_add, BitVec.add_assoc]
  constructor
  · refine Memory.read_of_bytes fun k hk => ?_
    rw [at_, h.byte _ _ (in_file.1 i hi k hk)]
    simp [List.getD, List.getElem?_eq_getElem (show i < main.length from hi)]
  · refine Memory.allows_of fun k hk => ?_
    rw [at_, perm_text h _ (by omega)]

theorem text_loaded (h : image.In helloFile slide m) (i n : Nat) (le : i + n ≤ 35) :
    bytesAt m (textAt slide + .ofNat 64 i) n = (text.drop i).take n := by
  apply List.ext_getElem
  · simp [bytesAt, length]
    omega
  · intro k hk _
    have hk : k < n := by simpa [bytesAt] using hk
    simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [show textAt slide + .ofNat 64 i + .ofNat 64 k = slide + .ofNat 64 (0x1000003CC + (i + k)) by
      simp only [textAt, BitVec.ofNat_add, BitVec.add_assoc]]
    rw [h.byte _ _ (in_file.2 (i + k) (by omega))]
    simp [List.getD, List.getElem?_eq_getElem (show i + k < text.length by rw [length]; omega)]

/-! ## The program -/

theorem page (aligned : slide.toNat % pageBytes = 0) (low : slide.toNat < 2 ^ 46) :
    entry slide &&& 0xFFFFFFFFFFFFF000#64 = slide + 0x100000000#64 := by
  have mask (x : BitVec 64) : x &&& 0xFFFFFFFFFFFFF000#64 = (x >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show 0xFFFFFFFFFFFFF000#64 = BitVec.allOnes 64 <<< 12 by decide]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ushiftRight]
    by_cases h : i < 12
    · simp [h]
    · simp [h, hi, show i - 12 < 64 by omega, show 12 + (i - 12) = i by omega]
  apply BitVec.eq_of_toNat_eq
  have e : (entry slide).toNat = slide.toNat + 0x100000378 := toNat_slide low _ (by decide)
  have p : (slide + 0x100000000#64).toNat = slide.toNat + 0x100000000 :=
    toNat_slide low 0x100000000 (by decide)
  rw [mask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e, p, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  simp only [pageBytes] at aligned
  omega

variable {s : Machine} {es : List Event} {n i : Nat}

/-- Writes to standard output so far have put out the first `i` bytes of the text. -/
abbrev Past (es : List Event) (i : Nat) : Prop := Printed es (text.take i)

theorem exits_well (loaded : CodeAt s.mem (entry slide) main) (pc : s.regs.pc = wordAt (entry slide) 13)
    (past : Printed es text) : Safe helloPost (n + 3) ⟨s, .running⟩ es := by
  refine .at 13 (instr := .moveWide 1 2 0 0 0) loaded pc (by decide) (by decide) ?_
  run_instr [withX18]
  intro v
  refine .at 14 (instr := .moveWide 0 2 0 1 16) (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc])
    (by decide) (by decide) ?_
  run_instr [withX18]
  intro w
  refine .exit (step_svc 15 (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc]) (by decide)
    (by decide)) (by simp) ?_
  exact ⟨text, past, .inl ⟨by simp, rfl⟩⟩

theorem exits_badly (loaded : CodeAt s.mem (entry slide) main) (pc : s.regs.pc = wordAt (entry slide) 17)
    (past : Past es i) : Safe helloPost (n + 3) ⟨s, .running⟩ es := by
  refine .at 17 (instr := .moveWide 0 2 0 1 0) loaded pc (by decide) (by decide) ?_
  run_instr [withX18]
  intro v
  refine .at 18 (instr := .moveWide 0 2 0 1 16) (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc])
    (by decide) (by decide) ?_
  run_instr [withX18]
  intro w
  refine .exit (step_svc 19 (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc]) (by decide)
    (by decide)) (by simp) ?_
  exact ⟨_, past, .inr ⟨by simp, List.take_prefix ..⟩⟩

/-- After CSINV: X0 is the count of the last write, or -1. -/
theorem compares {x : BitVec 64} (loaded : CodeAt s.mem (entry slide) main)
    (pc : s.regs.pc = wordAt (entry slide) 8) (x0 : s.regs.x[0] = x)
    (bad : x.msb = true ∨ x = 0#64 → ∀ t : Machine, t.mem = s.mem →
      t.regs.pc = wordAt (entry slide) 17 → Safe helloPost n ⟨t, .running⟩ es)
    (good : x.msb = false → x ≠ 0#64 → ∀ t : Machine, t.mem = s.mem → t.regs.x[0] = x →
      t.regs.x[2] = s.regs.x[2] → t.regs.x[8] = s.regs.x[8] →
      t.regs.pc = wordAt (entry slide) 10 → Safe helloPost n ⟨t, .running⟩ es) :
    Safe helloPost (n + 2) ⟨s, .running⟩ es := by
  refine .at 8 (instr := .addSubImm 1 1 1 0 0 0 31) loaded pc (by decide) (by decide) ?_
  rw [run_cmp_zero, show s.regs.getSp 0 = x from x0]
  intro v
  refine .at 9 (instr := .branchCond 8 0 13) (by exact loaded)
    (by simp [withX18, pc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
  have flags : holds 13#4 (addSub 1#1 x 0#64).2 = !(!x.msb && !(x == 0#64)) := by
    rw [holds_le, addSub_n, addSub_z, addSub_zero_v, addSub_sub]
    simp
  rw [run_branchCond]
  intro w
  by_cases taken : x.msb = true ∨ x = 0#64
  · have cond : holds 13#4 (addSub 1#1 x 0#64).2 = true := by
      rw [flags]
      rcases taken with h | h <;> simp [h]
    exact bad taken _ rfl (by simp [withX18, cond, pc, wordAt, BitVec.add_assoc])
  · have neg : x.msb = false := by simpa using fun h => taken (.inl h)
    have nonzero : x ≠ 0#64 := fun h => taken (.inr h)
    have cond : holds 13#4 (addSub 1#1 x 0#64).2 = false := by simp [flags, neg, nonzero]
    exact good neg nonzero _ rfl (by simp [withX18, x0]) (by simp [withX18]) (by simp [withX18])
      (by simp [withX18, cond, pc, wordAt, BitVec.add_assoc])

theorem printed_more {k : Nat} (past : Past es i) :
    Past (es ++ [.wrote 1#32 ((text.drop i).take k)]) (i + k) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact past.1 e h
    · simp [List.mem_singleton.mp h]
  · rw [List.flatMap_append, past.2, List.take_add]
    simp [Event.bytes]

/-- The top of the loop, when `i` bytes are out. -/
theorem loop_safe (loadedImage : image.In helloFile slide m) (low : slide.toNat < 2 ^ 46)
    (loaded : CodeAt m (entry slide) main) :
    ∀ left i es s, i + left = 35 → 0 < left → s.mem = m → s.regs.pc = wordAt (entry slide) 3 →
      s.regs.x[8] = textAt slide + .ofNat 64 i → s.regs.x[2] = .ofNat 64 left → Past es i →
      Safe helloPost (12 * left + 3) ⟨s, .running⟩ es := by
  intro left
  induction left using Nat.strongRecOn with
  | ind left ih =>
  intro i es s total more mem pc x8 x2 past
  subst mem
  refine Safe.more (n := (12 * (left - 1) + 3) + 3 + 2 + 1 + 1 + 3) ?_ (by omega)
  refine .at 3 (instr := .moveWide 0 2 0 4 16) loaded pc (by decide) (by decide) ?_
  run_instr [withX18]
  intro v3
  refine .at 4 (instr := .moveWide 0 2 0 1 0) (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc])
    (by decide) (by decide) ?_
  run_instr [withX18]
  intro v4
  refine .at 5 (instr := .logicReg 1 1 0 0 8 0 31 1) (by exact loaded)
    (by simp [pc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
  run_instr [withX18, x8]
  intro v5
  have start : (textAt slide + .ofNat 64 i).toNat = slide.toNat + (0x1000003CC + i) := by
    rw [show textAt slide + .ofNat 64 i = slide + .ofNat 64 (0x1000003CC + i) by
      simp only [textAt, BitVec.ofNat_add, BitVec.add_assoc]]
    exact toNat_slide low _ (by omega)
  refine .write (n := left) (step_svc 6 (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc])
    (by decide) (by decide)) (by simp) (by simpa using x2) (by omega) ?_ ?_ ?_
  · simp only [Vector.getElem_set]
    simp [start]
    omega
  · simp only [Vector.getElem_set]
    simp
    refine Memory.allows_of fun k hk => ?_
    rw [show textAt slide + .ofNat 64 i + .ofNat 64 k = slide + .ofNat 64 (0x1000003CC + (i + k)) by
      simp only [textAt, BitVec.ofNat_add, BitVec.add_assoc]]
    rw [perm_text loadedImage _ (by omega)]
  intro sent le
  have out : Past (es ++ [.wrote 1#32 (bytesAt s.mem (textAt slide + .ofNat 64 i) sent)]) (i + sent) := by
    rw [text_loaded loadedImage i sent (by omega)]
    exact printed_more past
  simp
  refine ⟨fun c => ?_, fun c errno _ _ => ?_, _, out, List.take_prefix ..⟩
  · refine .at 7 (instr := .condSelect 1 1 31 3 0 0 0) (by exact loaded)
      (by simp [returned, pc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
    run_instr [withX18, returned]
    intro v7
    refine compares (x := .ofNat 64 sent) (by exact loaded) (by simp [pc, wordAt, BitVec.add_assoc])
      (by simp) (fun _ t tm tpc => ?_) (fun _ nonzero t tm t0 t2 t8 tpc => ?_)
    · exact exits_badly (tm ▸ loaded) tpc out
    · have positive : 0 < sent := by
        refine Nat.pos_of_ne_zero fun h => nonzero ?_
        rw [h]
      have rest : BitVec.ofNat 64 left - .ofNat 64 sent = .ofNat 64 (left - sent) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have loaded' : CodeAt t.mem (entry slide) main := tm ▸ loaded
      have x2' : t.regs.x[2] = .ofNat 64 left := by simpa [x2] using t2
      have x8' : t.regs.x[8] = textAt slide + .ofNat 64 i := by simpa [x8] using t8
      refine .at 10 (instr := .addSubReg 1 0 0 0 0 0 8 8) loaded' tpc (by decide) (by decide) ?_
      run_instr_folded [withX18, addSub_add, t0, x8']
      intro v10
      refine .at 11 (instr := .addSubReg 1 1 1 0 0 0 2 2) (by exact loaded')
        (by simp [tpc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
      run_instr_folded [withX18, addSub_sub, t0, x2', rest]
      intro v11
      refine .at 12 (instr := .branchCond 0x7FFF7 0 1) (by exact loaded')
        (by simp [tpc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
      by_cases all : sent = left
      · subst all
        rw [run_branchCond]
        intro v12
        refine exits_well (by exact loaded')
          (by simp [withX18, holds_ne, addSub_z, addSub_sub, tpc, wordAt, BitVec.add_assoc]) ?_
        have whole : text.take (i + sent) = text := List.take_of_length_le (by rw [length]; omega)
        exact whole ▸ out
      · have some : BitVec.ofNat 64 (left - sent) ≠ 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        rw [run_branchCond]
        intro v12
        refine Safe.more (ih (left - sent) (by omega) (i + sent) _ _ (by omega) (by omega) tm
          (by simp [withX18, holds_ne, addSub_z, addSub_sub, rest, some, tpc, wordAt,
            BitVec.add_assoc]) ?_ (by simp [withX18]) out) (by omega)
        simp [withX18, BitVec.ofNat_add, BitVec.add_assoc]
  · refine .at 7 (instr := .condSelect 1 1 31 3 0 0 0) (by exact loaded)
      (by simp [returned, pc, wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
    run_instr [withX18, returned]
    intro v7
    refine compares (x := BitVec.allOnes 64) (by exact loaded)
      (by simp [pc, wordAt, BitVec.add_assoc]) (by simp) (fun _ t tm tpc => ?_)
      (fun positive => absurd positive (by decide))
    exact exits_badly (tm ▸ loaded) tpc out

theorem main_safe {file : Image} {p : Process} {inputs : Inputs} (start : Started helloFile file slide inputs p) :
    Safe helloPost 426 p [] := by
  obtain ⟨parsed', running, aligned, low, loadedImage, pc, _⟩ := start
  obtain rfl : image = file := Option.some.inj (parsed.symm.trans parsed')
  obtain ⟨s, status⟩ := p
  obtain rfl : status = .running := running
  have pc : s.regs.pc = entry slide := by
    rw [pc, show image.entry = 0x100000378 by decide +kernel]
  have loadedImage : image.In helloFile slide s.mem := loadedImage
  have loaded := code_loaded loadedImage aligned low
  refine .at 0 (instr := .adr 1 0 0 8) loaded (by simp [pc, wordAt]) (by decide) (by decide) ?_
  run_instr [withX18, pc, page aligned low]
  intro v0
  refine .at 1 (instr := .addSubImm 1 0 0 0 0x3CC 8 8) (by exact loaded) (by simp [wordAt])
    (by decide) (by decide) ?_
  run_instr [withX18]
  intro v1
  refine .at 2 (instr := .moveWide 0 2 0 35 2) (by exact loaded)
    (by simp [wordAt, BitVec.add_assoc]) (by decide) (by decide) ?_
  run_instr [withX18]
  intro v2
  exact loop_safe loadedImage low loaded 35 0 [] _ rfl (by decide) rfl
    (by simp [wordAt, BitVec.add_assoc]) (by simp [textAt, BitVec.add_assoc]) (by simp)
    ⟨by simp, by simp⟩

/-- However macOS loads `helloFile` and answers its writes, the program ends within 426 steps, and:

- it exits with 0 and has printed the text, or
- it exits with 1 and has printed a beginning of the text, or
- it was killed at a write, and has printed a beginning of the text.

It writes nothing to other descriptors, and never faults or leaves the model. -/
theorem hello_correct : Correct helloFile fun _ => helloPost :=
  correct_of_safe (by rw [parsed]; rfl) 426 fun _ _ _ _ => main_safe

end Arm64.Example
