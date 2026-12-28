-- SPDX-License-Identifier: Apache-2.0
module

/-! The numbers that instructions hold in packed form. -/

@[expose] public section
namespace Arm64

/-- The immediate of a logical instruction (`DecodeBitMasks` in the manual): a run of ones, turned
right, in an element of 2, 4, 8, 16, 32 or 64 bits, repeated. `none` if the fields are reserved. -/
def bitmask (n : BitVec 1) (immr imms : BitVec 6) : Option (BitVec 64) :=
  let sizes := (n ++ ~~~imms).toNat
  if sizes < 2 then none else
    let size := 2 ^ Nat.log2 sizes
    let ones := imms.toNat % size + 1
    if ones = size then none else
      some <| BitVec.ofNat 64 <| (List.range 64).foldl (init := 0) fun sum i =>
        if (i + immr.toNat) % size < ones then sum + 2 ^ i else sum

/-- Whether the instruction has its size for the fields, as 32-bit instructions leave N clear. -/
def bitmaskFor (sf n : BitVec 1) (immr imms : BitVec 6) : Option (BitVec 64) :=
  if sf = 0#1 ∧ n = 1#1 then none else bitmask n immr imms

/-- `n` copies of `x` -/
def copies {w : Nat} (x : BitVec w) (n : Nat) : BitVec (w * n) := x.replicate n

/-- The immediate of a vector instruction (`AdvSIMDExpandImm`), for one half of the vector. -/
def vecImmediate (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) : BitVec 64 :=
  let shift := 8 * (cmode.extractLsb' 1 2).toNat
  match (cmode.extractLsb' 1 3).toNat with
  | 0 | 1 | 2 | 3 => copies (imm8.setWidth 32 <<< shift) 2
  | 4 | 5 => copies (imm8.setWidth 16 <<< (8 * (cmode.extractLsb' 1 1).toNat)) 4
  | 6 => copies (if cmode.getLsbD 0 then (imm8 ++ 0xFFFF#16).setWidth 32
      else (imm8 ++ 0xFF#8).setWidth 32) 2
  | _ =>
    if !cmode.getLsbD 0 then
      if op = 0#1 then copies imm8 8
      else
        let byte (i : Nat) := (BitVec.ofBool (imm8.getLsbD i)).replicate 8
        byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0
    else
      let sign := imm8.extractLsb' 7 1
      let b := imm8.extractLsb' 6 1
      let low := imm8.extractLsb' 0 6
      if op = 0#1 then copies (sign ++ ~~~b ++ b.replicate 5 ++ low ++ 0#19) 2
      else sign ++ ~~~b ++ b.replicate 8 ++ low ++ 0#48

end Arm64
