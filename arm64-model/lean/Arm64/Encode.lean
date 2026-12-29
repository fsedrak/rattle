-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Instr

/-! The word of each instruction. Fields are listed from bit 31 down. -/

@[expose] public section
namespace Arm64

def encode : Instr → BitVec 32
  | .adr p lo hi rd => p ++ lo ++ 0b10000#5 ++ hi ++ rd
  | .addSubImm sf op s sh i rn rd => sf ++ op ++ s ++ 0b100010#6 ++ sh ++ i ++ rn ++ rd
  | .minMaxImm sf opc i rn rd => sf ++ 0b00100011100#11 ++ opc ++ i ++ rn ++ rd
  | .logicImm sf opc n r s rn rd => sf ++ opc ++ 0b100100#6 ++ n ++ r ++ s ++ rn ++ rd
  | .moveWide sf opc hw i rd => sf ++ opc ++ 0b100101#6 ++ hw ++ i ++ rd
  | .bitfield sf opc r s rn rd => sf ++ opc ++ 0b100110#6 ++ sf ++ r ++ s ++ rn ++ rd
  | .extract sf rm s rn rd => sf ++ 0b00100111#8 ++ sf ++ 0#1 ++ rm ++ s ++ rn ++ rd
  | .logicReg sf opc sh n rm i rn rd =>
      sf ++ opc ++ 0b01010#5 ++ sh ++ n ++ rm ++ i ++ rn ++ rd
  | .addSubReg sf op s sh rm i rn rd =>
      sf ++ op ++ s ++ 0b01011#5 ++ sh ++ 0#1 ++ rm ++ i ++ rn ++ rd
  | .addSubExt sf op s rm o i rn rd =>
      sf ++ op ++ s ++ 0b01011001#8 ++ rm ++ o ++ i ++ rn ++ rd
  | .addSubCarry sf op s rm rn rd =>
      sf ++ op ++ s ++ 0b11010000#8 ++ rm ++ 0#6 ++ rn ++ rd
  | .condCompare sf op rm c i rn f =>
      sf ++ op ++ 0b111010010#9 ++ rm ++ c ++ i ++ 0#1 ++ rn ++ 0#1 ++ f
  | .condSelect sf op rm c o2 rn rd =>
      sf ++ op ++ 0b011010100#9 ++ rm ++ c ++ 0#1 ++ o2 ++ rn ++ rd
  | .unary sf o rn rd => sf ++ 0b101101011000000#15 ++ o ++ rn ++ rd
  | .binary sf rm o rn rd => sf ++ 0b0011010110#10 ++ rm ++ o ++ rn ++ rd
  | .multiply sf op31 rm o0 ra rn rd =>
      sf ++ 0b0011011#7 ++ op31 ++ rm ++ o0 ++ ra ++ rn ++ rd
  | .branch l i => l ++ 0b00101#5 ++ i
  | .branchCond i k c => 0b01010100#8 ++ i ++ k ++ c
  | .compareBranch sf op i rt => sf ++ 0b011010#6 ++ op ++ i ++ rt
  | .testBranch b5 op b40 i rt => b5 ++ 0b011011#6 ++ op ++ b40 ++ i ++ rt
  | .branchReg opc rn => 0b110101100#9 ++ opc ++ 0b11111000000#11 ++ rn ++ 0#5
  | .svc i => 0b11010100000#11 ++ i ++ 0b00001#5
  | .brk i => 0b11010100001#11 ++ i ++ 0b00000#5
  | .hint i => 0b11010101000000110010#20 ++ i ++ 0b11111#5
  | .barrier crm op2 => 0b11010101000000110011#20 ++ crm ++ op2 ++ 0b11111#5
  | .loadLiteral opc v i rt => opc ++ 0b011#3 ++ v ++ 0b00#2 ++ i ++ rt
  | .pair opc v m l i rt2 rn rt =>
      opc ++ 0b101#3 ++ v ++ 0#1 ++ m ++ l ++ i ++ rt2 ++ rn ++ rt
  | .memImm9 sz v opc i m rn rt =>
      sz ++ 0b111#3 ++ v ++ 0b00#2 ++ opc ++ 0#1 ++ i ++ m ++ rn ++ rt
  | .memReg sz v opc rm o s rn rt =>
      sz ++ 0b111#3 ++ v ++ 0b00#2 ++ opc ++ 1#1 ++ rm ++ o ++ s ++ 0b10#2 ++ rn ++ rt
  | .memImm12 sz v opc i rn rt => sz ++ 0b111#3 ++ v ++ 0b01#2 ++ opc ++ i ++ rn ++ rt
  | .ordered sz l rn rt => sz ++ 0b0010001#7 ++ l ++ 0b011111111111#12 ++ rn ++ rt
  | .loadAcquirePc sz rn rt => sz ++ 0b11100010111111110000#20 ++ rn ++ rt
  | .orderedImm9 sz opc i rn rt =>
      sz ++ 0b011001#6 ++ opc ++ 0#1 ++ i ++ 0b00#2 ++ rn ++ rt
  | .atomic sz a r rs o3 opc rn rt =>
      sz ++ 0b111000#6 ++ a ++ r ++ 1#1 ++ rs ++ o3 ++ opc ++ 0b00#2 ++ rn ++ rt
  | .compareSwap sz l rs o0 rn rt =>
      sz ++ 0b0010001#7 ++ l ++ 1#1 ++ rs ++ o0 ++ 0b11111#5 ++ rn ++ rt
  | .vecImm q op abc cm d rd =>
      0#1 ++ q ++ op ++ 0b0111100000#10 ++ abc ++ cm ++ 0b01#2 ++ d ++ rd
  | .vecLogic q u sz rm rn rd =>
      0#1 ++ q ++ u ++ 0b01110#5 ++ sz ++ 1#1 ++ rm ++ 0b000111#6 ++ rn ++ rd
  | .vecCopy q op i5 i4 rn rd =>
      0#1 ++ q ++ op ++ 0b01110000#8 ++ i5 ++ 0#1 ++ i4 ++ 1#1 ++ rn ++ rd
  | .vecToScalar i5 rn rd => 0b01011110000#11 ++ i5 ++ 0b000001#6 ++ rn ++ rd
  | .vecCount q rn rd => 0#1 ++ q ++ 0b00111000100000010110#20 ++ rn ++ rd
  | .vecAcross q u sz o rn rd =>
      0#1 ++ q ++ u ++ 0b01110#5 ++ sz ++ 0b11000#5 ++ o ++ 0b10#2 ++ rn ++ rd
  | .fmovGeneral sf ft top toV rn rd =>
      sf ++ 0b0011110#7 ++ ft ++ 0b10#2 ++ top ++ 0b11#2 ++ toV ++ 0#6 ++ rn ++ rd
  | .fmovReg ft rn rd => 0b00011110#8 ++ ft ++ 0b100000010000#12 ++ rn ++ rd
  | .floatUnary ft o rn rd => 0b00011110#8 ++ ft ++ 1#1 ++ o ++ 0b10000#5 ++ rn ++ rd
  | .floatBinary ft rm o rn rd => 0b00011110#8 ++ ft ++ 1#1 ++ rm ++ o ++ 0b10#2 ++ rn ++ rd
  | .floatMulAdd ft o1 rm o0 ra rn rd => 0b00011111#8 ++ ft ++ o1 ++ rm ++ o0 ++ ra ++ rn ++ rd
  | .floatCompare ft rm rn e z =>
      0b00011110#8 ++ ft ++ 1#1 ++ rm ++ 0b001000#6 ++ rn ++ e ++ z ++ 0#3
  | .floatCondCompare ft rm c rn e f =>
      0b00011110#8 ++ ft ++ 1#1 ++ rm ++ c ++ 0b01#2 ++ rn ++ e ++ f
  | .floatSelect ft rm c rn rd => 0b00011110#8 ++ ft ++ 1#1 ++ rm ++ c ++ 0b11#2 ++ rn ++ rd
  | .floatImm ft i rd => 0b00011110#8 ++ ft ++ 1#1 ++ i ++ 0b10000000#8 ++ rd
  | .floatInt sf ft m o rn rd => sf ++ 0b0011110#7 ++ ft ++ 1#1 ++ m ++ o ++ 0#6 ++ rn ++ rd

end Arm64
