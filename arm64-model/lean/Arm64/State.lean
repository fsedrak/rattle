-- SPDX-License-Identifier: Apache-2.0
module

/-! The registers that a user program sees, and byte-addressed memory. -/

@[expose] public section
namespace Arm64

/-- The number of a register, as instructions hold it. -/
abbrev Reg := BitVec 5

abbrev Addr := BitVec 64

/-- The condition flags. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr, Inhabited

/-- In the order of the `nzcv` field of an instruction. -/
def Flags.ofBits (b : BitVec 4) : Flags :=
  ⟨b.getLsbD 3, b.getLsbD 2, b.getLsbD 1, b.getLsbD 0⟩

def Flags.toBits (f : Flags) : BitVec 4 :=
  BitVec.ofBool f.n ++ BitVec.ofBool f.z ++ BitVec.ofBool f.c ++ BitVec.ofBool f.v

@[ext] structure Regs where
  /-- X0 to X30, and SP at 31. As an operand, 31 is SP or zero, as the instruction says. -/
  x : Vector (BitVec 64) 32
  v : Vector (BitVec 128) 32
  pc : Addr
  flags : Flags

namespace Regs

/-- Register `r`, where 31 is zero. -/
def get (s : Regs) (r : Reg) : BitVec 64 :=
  if r = 31#5 then 0#64 else s.x[r.toNat]'r.isLt

/-- Register `r`, where 31 is SP. -/
def getSp (s : Regs) (r : Reg) : BitVec 64 := s.x[r.toNat]'r.isLt

/-- Writes `r`, where a write to 31 is lost. -/
def set (s : Regs) (r : Reg) (a : BitVec 64) : Regs :=
  if r = 31#5 then s else { s with x := s.x.set r.toNat a r.isLt }

/-- Writes `r`, where 31 is SP. -/
def setSp (s : Regs) (r : Reg) (a : BitVec 64) : Regs :=
  { s with x := s.x.set r.toNat a r.isLt }

def getV (s : Regs) (r : Reg) : BitVec 128 := s.v[r.toNat]'r.isLt

def setV (s : Regs) (r : Reg) (a : BitVec 128) : Regs :=
  { s with v := s.v.set r.toNat a r.isLt }

end Regs

/-- What a program may do to a byte. -/
structure Perm where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The contents and the rights of each address. A byte with no right is unmapped. -/
structure Memory where
  byte : Addr → BitVec 8
  perm : Addr → Perm

namespace Memory

/-- The `n` bytes from `a`, little-endian. Addresses wrap around. -/
def read (m : Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => m.read (a + 1#64) n ++ m.byte a

def setByte (m : Memory) (a : Addr) (b : BitVec 8) : Memory :=
  { m with byte := fun a' => if a' = a then b else m.byte a' }

def write (m : Memory) (a : Addr) : (n : Nat) → BitVec (8 * n) → Memory
  | 0, _ => m
  | n + 1, v => (m.setByte a (v.setWidth 8)).write (a + 1#64) n ((v >>> 8).setWidth (8 * n))

/-- Whether each of the `n` bytes from `a` has the right `p`. -/
def allows (m : Memory) (p : Perm → Bool) (a : Addr) : Nat → Bool
  | 0 => true
  | n + 1 => p (m.perm a) && m.allows p (a + 1#64) n

end Memory
end Arm64
