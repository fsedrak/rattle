-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.State

/-! The system calls of macOS on files, but for `write`. For each it says what macOS reads from the
program's memory and where it puts something. One definition in `Process.lean` gives all of them a
meaning. -/

@[expose] public section
namespace Arm64.MacOS

/-- How many bytes there are at an address that a program passes. -/
inductive Extent
  /-- A path, which ends with a zero. macOS reads no more than 1024 bytes of it. -/
  | path
  /-- As many as this argument says -/
  | argument (index : Nat)
  | exactly (size : Nat)
  deriving DecidableEq, Repr

/-- A system call. Its arguments are in X0 and the registers after it. -/
structure Call where
  /-- In X16 -/
  number : Nat
  /-- How many arguments it has -/
  count : Nat
  /-- The arguments that are addresses of what macOS reads -/
  reads : List (Nat × Extent) := []
  /-- The argument that is the address of what macOS puts there. If the size is an argument, macOS
  may put less, and answers how much. -/
  fills : Option (Nat × Extent) := none
  deriving DecidableEq, Repr

/-- The size of `struct stat` -/
abbrev statBytes : Nat := 144

def calls : List Call := [
  -- read(file, to, size)
  { number := 3, count := 3, fills := some (1, .argument 2) },
  -- close(file)
  { number := 6, count := 1 },
  -- pread(file, to, size, offset)
  { number := 153, count := 4, fills := some (1, .argument 2) },
  -- pwrite(file, from, size, offset)
  { number := 154, count := 4, reads := [(1, .argument 2)] },
  -- lseek(file, offset, origin)
  { number := 199, count := 3 },
  -- fstat64(file, to)
  { number := 339, count := 2, fills := some (1, .exactly statBytes) },
  -- openat(folder, path, flags, mode)
  { number := 463, count := 4, reads := [(1, .path)] },
  -- fstatat64(folder, path, to, flags)
  { number := 470, count := 4, reads := [(1, .path)], fills := some (2, .exactly statBytes) },
  -- unlinkat(folder, path, flags)
  { number := 472, count := 3, reads := [(1, .path)] },
  -- renameatx_np(folder, from, folder, to, flags)
  { number := 488, count := 5, reads := [(1, .path), (3, .path)] }]

def callOf (number : Nat) : Option Call := calls.find? fun call => call.number == number

/-- How many of these bytes there are up to the first zero, and with it -/
def pathBytes (m : Memory) (a : Addr) : (most : Nat) → Nat
  | 0 => 0
  | most + 1 => if m.byte a = 0#8 then 1 else pathBytes m (a + 1#64) most + 1

/-- How many bytes are at `a`, for these arguments -/
def Extent.size (m : Memory) (x : Nat → BitVec 64) (a : Addr) : Extent → Nat
  | .path => pathBytes m a 1024
  | .argument index => (x index).toNat
  | .exactly size => size

/-- `m` with these bytes from `a` -/
def fill (m : Memory) (a : Addr) (bytes : List (BitVec 8)) : Memory :=
  { m with byte := fun b => bytes[(b - a).toNat]?.getD (m.byte b) }

end Arm64.MacOS
