-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.State

/-! Executable files of macOS (Mach-O), and what of them is in memory when a program starts. `parse`
takes only files for which dyld has nothing to do but map them and load libSystem: no pointers to
fix up, no other library, no initializers and no thread-local variables. -/

@[expose] public section
namespace Arm64.MacOS

structure File where
  size : Nat
  /-- The byte at an offset below `size` -/
  byte : Nat → BitVec 8

namespace File

/-- The little-endian number of `n` bytes at an offset. -/
def number (f : File) (at_ : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (f.byte at_).toNat + 256 * f.number (at_ + 1) n

def u32 (f : File) (at_ : Nat) : Nat := f.number at_ 4
def u64 (f : File) (at_ : Nat) : Nat := f.number at_ 8

/-- Whether the text `s` and a zero are at an offset. -/
def says (f : File) (at_ : Nat) (s : String) : Bool :=
  (s.toList.zipIdx.all fun (c, i) => (f.byte (at_ + i)).toNat == c.toNat) &&
    f.byte (at_ + s.length) == 0#8

/-- The file whose bytes are those of a number, lowest first. -/
def ofNat (size n : Nat) : File := ⟨size, fun i => .ofNat 8 (n >>> (8 * i))⟩

end File

abbrev pageBytes : Nat := 16384

/-- A run of pages, at addresses before the slide. -/
structure Segment where
  start : Nat
  size : Nat
  fileStart : Nat
  fileSize : Nat
  perm : Perm
  deriving DecidableEq, Repr

structure Image where
  segments : List Segment
  /-- The address of `main`, before the slide -/
  entry : Nat
  deriving DecidableEq, Repr

/-- LC_SEGMENT_64, or `none` if it needs more than mapping. -/
def parseSegment (f : File) (at_ size : Nat) : Option Segment := do
  let fileSize := f.u64 (at_ + 48)
  let s : Segment := {
    start := f.u64 (at_ + 24), size := f.u64 (at_ + 32)
    fileStart := f.u64 (at_ + 40), fileSize
    perm :=
      let prot := f.u32 (at_ + 60)
      -- dyld makes segments with the flag SG_READ_ONLY read-only before the program starts.
      ⟨prot.testBit 0, prot.testBit 1 && !(f.u32 (at_ + 68)).testBit 4, prot.testBit 2⟩ }
  let sections := f.u32 (at_ + 64)
  guard (size = 72 + 80 * sections)
  guard (s.start % pageBytes = 0 ∧ s.size % pageBytes = 0 ∧ s.fileStart % pageBytes = 0)
  guard (s.fileSize ≤ s.size ∧ s.fileStart + s.fileSize ≤ f.size)
  -- Of the types of sections, these are plain bytes, zeros, and constants that the linker merged.
  guard <| (List.range sections).all fun i =>
    [0, 1, 2, 3, 4, 14].contains (f.u32 (at_ + 72 + 80 * i + 64) % 256)
  return s

/-- LC_DYLD_CHAINED_FIXUPS with nothing to fix. -/
def noFixups (f : File) (at_ : Nat) : Bool :=
  let data := f.u32 (at_ + 8)
  let starts := data + f.u32 (data + 4)
  f.u32 (data + 16) == 0 && f.u32 starts ≤ 16 &&
    (List.range (f.u32 starts)).all fun i => f.u32 (starts + 4 + 4 * i) == 0

/-- What the load commands say. -/
structure Commands where
  segments : List Segment := []
  main : Option Nat := none

/-- One load command. Those that say nothing about memory are passed over, and others refused. -/
def parseCommand (f : File) (at_ size : Nat) (c : Commands) : Option Commands :=
  match f.u32 at_ with
  | 0x19 => do return { c with segments := c.segments ++ [← parseSegment f at_ size] }
  | 0x80000028 => do  -- LC_MAIN
    guard c.main.isNone
    return { c with main := some (f.u64 (at_ + 8)) }
  | 0x80000034 => do  -- LC_DYLD_CHAINED_FIXUPS
    guard (noFixups f at_)
    return c
  | 0x0E => do  -- LC_LOAD_DYLINKER
    guard (f.says (at_ + f.u32 (at_ + 8)) "/usr/lib/dyld")
    return c
  | 0x0C => do  -- LC_LOAD_DYLIB
    guard (f.says (at_ + f.u32 (at_ + 8)) "/usr/lib/libSystem.B.dylib")
    return c
  -- Symbols, exports, UUID, build and source version, function starts, data in code, signature
  | 0x02 | 0x0B | 0x80000033 | 0x1B | 0x32 | 0x2A | 0x26 | 0x29 | 0x1D => some c
  | _ => none

def parseCommands (f : File) : (count at_ last : Nat) → Commands → Option Commands
  | 0, at_, last, c => do
    guard (at_ = last)
    return c
  | count + 1, at_, last, c => do
    let size := f.u32 (at_ + 4)
    guard (8 ≤ size ∧ at_ + size ≤ last)
    parseCommands f count (at_ + size) last (← parseCommand f at_ size c)

/-- Whether each segment ends before the next one starts. -/
def ascending : List Segment → Bool
  | s :: t :: rest => s.start + s.size ≤ t.start && ascending (t :: rest)
  | _ => true

/-- The image of an executable for arm64, or `none` for any file that the model leaves out. -/
def parse (f : File) : Option Image := do
  guard (f.u32 0 = 0xFEEDFACF ∧ f.u32 4 = 0x0100000C ∧ f.u32 8 % 2 ^ 24 = 0)
  guard (f.u32 12 = 2 ∧ (f.u32 24).testBit 21)  -- MH_EXECUTE, MH_PIE
  let last := 32 + f.u32 20
  guard (last ≤ f.size)
  let c ← parseCommands f (f.u32 16) 32 last {}
  guard (ascending c.segments)
  -- __PAGEZERO, which keeps the lowest addresses free, is not mapped.
  let segments := c.segments.filter fun s => s.perm ≠ ⟨false, false, false⟩ ∨ s.fileSize ≠ 0
  let text ← segments.head?
  guard (text.fileStart = 0 ∧ last ≤ text.fileSize ∧ text.perm = ⟨true, false, true⟩)
  guard (segments.all fun s => s.start + s.size ≤ 2 ^ 40)
  return ⟨segments, text.start + (← c.main)⟩

namespace Image

/-- The segment that has the address `a`, before the slide. -/
def segmentAt (image : Image) (a : Nat) : Option Segment :=
  image.segments.find? fun s => s.start ≤ a ∧ a < s.start + s.size

/-- The byte at `a`: from the file, or zero. `none` outside the image and between the end of what the
file gives and the end of that page, where the model makes no claim. -/
def byteAt (image : Image) (f : File) (a : Nat) : Option (BitVec 8) := do
  let s ← image.segmentAt a
  let i := a - s.start
  if i < s.fileSize then return f.byte (s.fileStart + i)
  else if (s.fileSize + pageBytes - 1) / pageBytes * pageBytes ≤ i then return 0#8
  else none

/-- `m` holds the image, moved up by `slide`. -/
structure In (image : Image) (f : File) (slide : Addr) (m : Memory) : Prop where
  perm : ∀ a s, image.segmentAt a = some s → m.perm (slide + .ofNat 64 a) = s.perm
  byte : ∀ a b, image.byteAt f a = some b → m.byte (slide + .ofNat 64 a) = b

end Image
end Arm64.MacOS
