-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Encode
public import Arm64.Bitmask

/-! Which instruction a word is. `none` is a word that the model leaves out. It may be undefined on
a processor, unpredictable, or an instruction not modelled yet. -/

@[expose] public section
namespace Arm64

/-- Whether an instruction with writeback also uses its base for data. SP is never data. -/
def baseClash (v : BitVec 1) (rn rt : Reg) : Bool := v == 0#1 && rn == rt && rn != 31#5

/-- What `size`, `v` and `opc` of a load or store ask for. `prefetch` says if they may be PRFM. -/
def memOpValid (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) (prefetch : Bool) : Bool :=
  if v == 1#1 then opc.getLsbD 1 == false || size == 0#2
  else if size == 3#2 then opc != 3#2 && (opc != 2#2 || prefetch)
  else size != 2#2 || opc != 3#2

/-- The values of the fields that the model covers. -/
def Instr.valid : Instr → Bool
  | .adr .. | .addSubImm .. | .addSubCarry .. | .condCompare .. | .condSelect .. | .branch ..
  | .branchCond .. | .compareBranch .. | .svc _ | .brk _ | .minMaxImm .. | .ordered ..
  | .loadAcquirePc .. | .compareSwap .. => true
  | .logicImm sf _ n r s _ _ => (bitmaskFor sf n r s).isSome
  | .moveWide sf opc hw _ _ => opc != 1#2 && (sf == 1#1 || hw.getLsbD 1 == false)
  | .bitfield sf opc r s _ _ =>
      opc != 3#2 && (sf == 1#1 || r.getLsbD 5 == false && s.getLsbD 5 == false)
  | .extract sf _ s _ _ => sf == 1#1 || s.getLsbD 5 == false
  | .logicReg sf _ _ _ _ i _ _ => sf == 1#1 || i.getLsbD 5 == false
  | .addSubReg sf _ _ sh _ i _ _ => sh != 3#2 && (sf == 1#1 || i.getLsbD 5 == false)
  | .addSubExt _ _ _ _ _ i _ _ => i.ule 4#3
  | .unary sf o _ _ => o.ule 8#6 && (o != 3#6 || sf == 1#1)
  | .binary _ _ o _ _ => o == 2#6 || o == 3#6 || 8#6 ≤ o && o ≤ 11#6 || 24#6 ≤ o && o ≤ 27#6
  | .multiply sf op _ o0 ra _ _ =>
      op == 0#3 || sf == 1#1 &&
        (op == 1#3 || op == 5#3 || (op == 2#3 || op == 6#3) && o0 == 0#1 && ra == 31#5)
  | .testBranch .. => true
  | .branchReg opc _ => opc != 3#2
  | .hint i => i == 0#7 || i == 1#7 || i == 32#7 || i == 34#7 || i == 36#7 || i == 38#7
  | .barrier crm op => op == 4#3 && crm != 0#4 && crm != 4#4 || op == 5#3 || op == 6#3 && crm == 15#4
  | .loadLiteral opc v _ _ => v == 0#1 || opc != 3#2
  | .pair opc v m l _ rt2 rn rt =>
      opc != 3#2 && (v == 1#1 || opc != 1#2 || l == 1#1 && m != 0#2) &&
        (l == 0#1 || rt != rt2) &&
        (m == 0#2 || m == 2#2 || !baseClash v rn rt && !baseClash v rn rt2)
  | .memImm9 sz v opc _ m rn rt =>
      m != 2#2 && memOpValid sz v opc (m == 0#2) && (m == 0#2 || !baseClash v rn rt)
  | .memReg sz v opc _ o _ _ _ => o.getLsbD 1 && memOpValid sz v opc true
  | .memImm12 sz v opc _ _ _ => memOpValid sz v opc true
  | .orderedImm9 sz opc _ _ _ => memOpValid sz 0#1 opc false
  | .atomic _ _ _ _ o3 opc _ _ => o3 == 0#1 || opc == 0#3
  | .vecImm q op _ cm _ _ => cm != 15#4 || op == 0#1 || q == 1#1
  | .vecLogic .. | .vecCount .. => true
  | .vecToScalar i5 _ _ => i5 &&& 15#5 != 0#5
  | .vecAcross q u sz o _ _ =>
      (o == 3#5 || o == 27#5 && u == 0#1) && sz != 3#2 && (sz != 2#2 || q == 1#1)
  | .vecCopy q op i5 i4 _ _ =>
      (i5 &&& 15#5) != 0#5 &&
      if op == 1#1 then q == 1#1
      else if i4 == 0#4 || i4 == 1#4 then i5 &&& 7#5 != 0#5 || q == 1#1
      else if i4 == 3#4 then q == 1#1
      else if i4 == 5#4 then i5 &&& 3#5 != 0#5 || i5 &&& 7#5 == 4#5 && q == 1#1
      else i4 == 7#4 && (if i5 &&& 7#5 == 0#5 then q == 1#1 else q == 0#1)
  | .fmovGeneral sf ft top _ _ _ =>
      sf == 0#1 && ft == 0#2 && top == 0#1 || sf == 1#1 && ft == 1#2 && top == 0#1 ||
        sf == 1#1 && ft == 2#2 && top == 1#1
  | .fmovReg ft _ _ => ft == 0#2 || ft == 1#2
  | .floatUnary ft o _ _ =>
      (ft == 0#2 || ft == 1#2) &&
        (1#6 ≤ o && o ≤ 3#6 || o == 4#6 && ft == 1#2 || o == 5#6 && ft == 0#2 ||
          8#6 ≤ o && o ≤ 12#6 || o == 14#6 || o == 15#6)
  | .floatBinary ft _ o _ _ => (ft == 0#2 || ft == 1#2) && o ≤ 8#4
  | .floatMulAdd ft .. | .floatCondCompare ft .. | .floatSelect ft .. | .floatImm ft .. =>
      ft == 0#2 || ft == 1#2
  | .floatCompare ft rm _ _ z => (ft == 0#2 || ft == 1#2) && (z == 0#1 || rm == 0#5)
  | .floatInt _ ft m o _ _ =>
      (ft == 0#2 || ft == 1#2) && (o ≤ 1#3 || o ≤ 5#3 && m == 0#2)

/-- The instruction of the first class whose fixed bits `w` has. -/
def classify (w : BitVec 32) : Option Instr :=
  let f (lo len : Nat) : BitVec len := w.extractLsb' lo len
  let is (mask value : BitVec 32) : Bool := w &&& mask == value
  let rd := f 0 5
  let rn := f 5 5
  let rm := f 16 5
  let sf := f 31 1
  if is 0x1F000000 0x10000000 then some (.adr sf (f 29 2) (f 5 19) rd)
  else if is 0x1F800000 0x11000000 then
    some (.addSubImm sf (f 30 1) (f 29 1) (f 22 1) (f 10 12) rn rd)
  else if is 0x7FF00000 0x11C00000 then some (.minMaxImm sf (f 18 2) (f 10 8) rn rd)
  else if is 0x1F800000 0x12000000 then
    some (.logicImm sf (f 29 2) (f 22 1) (f 16 6) (f 10 6) rn rd)
  else if is 0x1F800000 0x12800000 then some (.moveWide sf (f 29 2) (f 21 2) (f 5 16) rd)
  else if is 0x1F800000 0x13000000 && f 22 1 == sf then
    some (.bitfield sf (f 29 2) (f 16 6) (f 10 6) rn rd)
  else if is 0x7FA00000 0x13800000 && f 22 1 == sf then some (.extract sf rm (f 10 6) rn rd)
  else if is 0x1F000000 0x0A000000 then
    some (.logicReg sf (f 29 2) (f 22 2) (f 21 1) rm (f 10 6) rn rd)
  else if is 0x1F200000 0x0B000000 then
    some (.addSubReg sf (f 30 1) (f 29 1) (f 22 2) rm (f 10 6) rn rd)
  else if is 0x1FE00000 0x0B200000 then
    some (.addSubExt sf (f 30 1) (f 29 1) rm (f 13 3) (f 10 3) rn rd)
  else if is 0x1FE0FC00 0x1A000000 then some (.addSubCarry sf (f 30 1) (f 29 1) rm rn rd)
  else if is 0x3FE00410 0x3A400000 then
    some (.condCompare sf (f 30 1) rm (f 12 4) (f 11 1) rn (f 0 4))
  else if is 0x3FE00800 0x1A800000 then
    some (.condSelect sf (f 30 1) rm (f 12 4) (f 10 1) rn rd)
  else if is 0x7FFF0000 0x5AC00000 then some (.unary sf (f 10 6) rn rd)
  else if is 0x7FE00000 0x1AC00000 then some (.binary sf rm (f 10 6) rn rd)
  else if is 0x7F000000 0x1B000000 then
    some (.multiply sf (f 21 3) rm (f 15 1) (f 10 5) rn rd)
  else if is 0x7C000000 0x14000000 then some (.branch sf (f 0 26))
  else if is 0xFF000000 0x54000000 then some (.branchCond (f 5 19) (f 4 1) (f 0 4))
  else if is 0x7E000000 0x34000000 then some (.compareBranch sf (f 24 1) (f 5 19) rd)
  else if is 0x7E000000 0x36000000 then some (.testBranch sf (f 24 1) (f 19 5) (f 5 14) rd)
  else if is 0xFF9FFC1F 0xD61F0000 then some (.branchReg (f 21 2) rn)
  else if is 0xFFE0001F 0xD4000001 then some (.svc (f 5 16))
  else if is 0xFFE0001F 0xD4200000 then some (.brk (f 5 16))
  else if is 0xFFFFF01F 0xD503201F then some (.hint (f 5 7))
  else if is 0xFFFFF01F 0xD503301F then some (.barrier (f 8 4) (f 5 3))
  else if is 0x3B000000 0x18000000 then some (.loadLiteral (f 30 2) (f 26 1) (f 5 19) rd)
  else if is 0x3A000000 0x28000000 then
    some (.pair (f 30 2) (f 26 1) (f 23 2) (f 22 1) (f 15 7) (f 10 5) rn rd)
  else if is 0x3B200000 0x38000000 then
    some (.memImm9 (f 30 2) (f 26 1) (f 22 2) (f 12 9) (f 10 2) rn rd)
  else if is 0x3B200C00 0x38200800 then
    some (.memReg (f 30 2) (f 26 1) (f 22 2) rm (f 13 3) (f 12 1) rn rd)
  else if is 0x3B000000 0x39000000 then
    some (.memImm12 (f 30 2) (f 26 1) (f 22 2) (f 10 12) rn rd)
  else if is 0x3FBFFC00 0x089FFC00 then some (.ordered (f 30 2) (f 22 1) rn rd)
  else if is 0x3FFFFC00 0x38BFC000 then some (.loadAcquirePc (f 30 2) rn rd)
  else if is 0x3F200C00 0x19000000 then some (.orderedImm9 (f 30 2) (f 22 2) (f 12 9) rn rd)
  else if is 0x3F200C00 0x38200000 then
    some (.atomic (f 30 2) (f 23 1) (f 22 1) rm (f 15 1) (f 12 3) rn rd)
  else if is 0x3FA07C00 0x08A07C00 then
    some (.compareSwap (f 30 2) (f 22 1) rm (f 15 1) rn rd)
  else if is 0x9FF80C00 0x0F000400 then
    some (.vecImm (f 30 1) (f 29 1) (f 16 3) (f 12 4) (f 5 5) rd)
  else if is 0x9F20FC00 0x0E201C00 then
    some (.vecLogic (f 30 1) (f 29 1) (f 22 2) rm rn rd)
  else if is 0x9FE08400 0x0E000400 then
    some (.vecCopy (f 30 1) (f 29 1) rm (f 11 4) rn rd)
  else if is 0xFFE0FC00 0x5E000400 then some (.vecToScalar rm rn rd)
  else if is 0xBFFFFC00 0x0E205800 then some (.vecCount (f 30 1) rn rd)
  else if is 0x9F3E0C00 0x0E300800 then
    some (.vecAcross (f 30 1) (f 29 1) (f 22 2) (f 12 5) rn rd)
  else if is 0x7F36FC00 0x1E260000 then
    some (.fmovGeneral sf (f 22 2) (f 19 1) (f 16 1) rn rd)
  else if is 0xFF3FFC00 0x1E204000 then some (.fmovReg (f 22 2) rn rd)
  else if is 0xFF207C00 0x1E204000 then some (.floatUnary (f 22 2) (f 15 6) rn rd)
  else if is 0xFF200C00 0x1E200800 then some (.floatBinary (f 22 2) rm (f 12 4) rn rd)
  else if is 0xFF000000 0x1F000000 then
    some (.floatMulAdd (f 22 2) (f 21 1) rm (f 15 1) (f 10 5) rn rd)
  else if is 0xFF20FC07 0x1E202000 then some (.floatCompare (f 22 2) rm rn (f 4 1) (f 3 1))
  else if is 0xFF200C00 0x1E200400 then
    some (.floatCondCompare (f 22 2) rm (f 12 4) rn (f 4 1) (f 0 4))
  else if is 0xFF200C00 0x1E200C00 then some (.floatSelect (f 22 2) rm (f 12 4) rn rd)
  else if is 0xFF201FE0 0x1E201000 then some (.floatImm (f 22 2) (f 13 8) rd)
  else if is 0x7F20FC00 0x1E200000 then
    some (.floatInt sf (f 22 2) (f 19 2) (f 16 3) rn rd)
  else none

def decode (w : BitVec 32) : Option Instr := (classify w).filter Instr.valid

end Arm64
