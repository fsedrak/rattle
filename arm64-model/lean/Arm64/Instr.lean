-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.State

/-! The instructions, one constructor for each encoding class of the Arm manual, with the fields of
the encoding under the manual's names. `Encode` shows where each field stands, `Decode` which values
are modelled, and `Exec` what they mean. -/

@[expose] public section
namespace Arm64

inductive Instr
  -- Arithmetic and logic on immediates
  /-- ADR, or ADRP if `page`. -/
  | adr (page : BitVec 1) (immlo : BitVec 2) (immhi : BitVec 19) (rd : Reg)
  /-- ADD, ADDS, SUB, SUBS -/
  | addSubImm (sf op s sh : BitVec 1) (imm12 : BitVec 12) (rn rd : Reg)
  /-- SMAX, UMAX, SMIN, UMIN -/
  | minMaxImm (sf : BitVec 1) (opc : BitVec 2) (imm8 : BitVec 8) (rn rd : Reg)
  /-- AND, ORR, EOR, ANDS -/
  | logicImm (sf : BitVec 1) (opc : BitVec 2) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : Reg)
  /-- MOVN, MOVZ, MOVK -/
  | moveWide (sf : BitVec 1) (opc hw : BitVec 2) (imm16 : BitVec 16) (rd : Reg)
  /-- SBFM, BFM, UBFM -/
  | bitfield (sf : BitVec 1) (opc : BitVec 2) (immr imms : BitVec 6) (rn rd : Reg)
  /-- EXTR -/
  | extract (sf : BitVec 1) (rm : Reg) (imms : BitVec 6) (rn rd : Reg)
  -- Arithmetic and logic on registers
  /-- AND, BIC, ORR, ORN, EOR, EON, ANDS, BICS -/
  | logicReg (sf : BitVec 1) (opc shift : BitVec 2) (n : BitVec 1) (rm : Reg) (imm6 : BitVec 6)
      (rn rd : Reg)
  /-- ADD, ADDS, SUB, SUBS with a shifted register -/
  | addSubReg (sf op s : BitVec 1) (shift : BitVec 2) (rm : Reg) (imm6 : BitVec 6) (rn rd : Reg)
  /-- ADD, ADDS, SUB, SUBS with an extended register -/
  | addSubExt (sf op s : BitVec 1) (rm : Reg) (option imm3 : BitVec 3) (rn rd : Reg)
  /-- ADC, ADCS, SBC, SBCS -/
  | addSubCarry (sf op s : BitVec 1) (rm rn rd : Reg)
  /-- CCMN, CCMP. `rm` is a number if `imm`. -/
  | condCompare (sf op : BitVec 1) (rm : Reg) (cond : BitVec 4) (imm : BitVec 1) (rn : Reg)
      (nzcv : BitVec 4)
  /-- CSEL, CSINC, CSINV, CSNEG -/
  | condSelect (sf op : BitVec 1) (rm : Reg) (cond : BitVec 4) (o2 : BitVec 1) (rn rd : Reg)
  /-- RBIT, REV16, REV32, REV, CLZ, CLS, CTZ, CNT, ABS -/
  | unary (sf : BitVec 1) (opcode : BitVec 6) (rn rd : Reg)
  /-- UDIV, SDIV, LSLV, LSRV, ASRV, RORV, SMAX, UMAX, SMIN, UMIN -/
  | binary (sf : BitVec 1) (rm : Reg) (opcode : BitVec 6) (rn rd : Reg)
  /-- MADD, MSUB, SMADDL, SMSUBL, SMULH, UMADDL, UMSUBL, UMULH -/
  | multiply (sf : BitVec 1) (op31 : BitVec 3) (rm : Reg) (o0 : BitVec 1) (ra rn rd : Reg)
  -- Control flow
  /-- B, BL -/
  | branch (link : BitVec 1) (imm26 : BitVec 26)
  /-- B.cond, or BC.cond if `consistent` -/
  | branchCond (imm19 : BitVec 19) (consistent : BitVec 1) (cond : BitVec 4)
  /-- CBZ, CBNZ -/
  | compareBranch (sf op : BitVec 1) (imm19 : BitVec 19) (rt : Reg)
  /-- TBZ, TBNZ -/
  | testBranch (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : Reg)
  /-- BR, BLR, RET -/
  | branchReg (opc : BitVec 2) (rn : Reg)
  | svc (imm16 : BitVec 16)
  | brk (imm16 : BitVec 16)
  /-- NOP, YIELD, BTI -/
  | hint (imm7 : BitVec 7)
  /-- DSB, DMB, ISB -/
  | barrier (crm : BitVec 4) (op2 : BitVec 3)
  -- Memory. `v` says that `rt` is a vector register.
  /-- LDR, LDRSW, PRFM from an address relative to PC -/
  | loadLiteral (opc : BitVec 2) (v : BitVec 1) (imm19 : BitVec 19) (rt : Reg)
  /-- LDP, STP, LDPSW, LDNP, STNP -/
  | pair (opc : BitVec 2) (v : BitVec 1) (mode : BitVec 2) (l : BitVec 1) (imm7 : BitVec 7)
      (rt2 rn rt : Reg)
  /-- Loads, stores and prefetches at an unscaled offset, or with writeback -/
  | memImm9 (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) (imm9 : BitVec 9) (mode : BitVec 2)
      (rn rt : Reg)
  /-- Loads, stores and prefetches with a register as offset -/
  | memReg (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) (rm : Reg) (option : BitVec 3)
      (s : BitVec 1) (rn rt : Reg)
  /-- Loads, stores and prefetches at a scaled offset -/
  | memImm12 (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) (imm12 : BitVec 12) (rn rt : Reg)
  /-- LDAR, STLR -/
  | ordered (size : BitVec 2) (l : BitVec 1) (rn rt : Reg)
  /-- LDAPR -/
  | loadAcquirePc (size : BitVec 2) (rn rt : Reg)
  /-- STLUR, LDAPUR, LDAPURS -/
  | orderedImm9 (size opc : BitVec 2) (imm9 : BitVec 9) (rn rt : Reg)
  /-- LDADD, LDCLR, LDEOR, LDSET, LDSMAX, LDSMIN, LDUMAX, LDUMIN, SWP -/
  | atomic (size : BitVec 2) (a r : BitVec 1) (rs : Reg) (o3 : BitVec 1) (opc : BitVec 3)
      (rn rt : Reg)
  /-- CAS -/
  | compareSwap (size : BitVec 2) (l : BitVec 1) (rs : Reg) (o0 : BitVec 1) (rn rt : Reg)
  -- Vectors
  /-- MOVI, MVNI, ORR, BIC, FMOV of an immediate -/
  | vecImm (q op : BitVec 1) (abc : BitVec 3) (cmode : BitVec 4) (defgh rd : BitVec 5)
  /-- AND, BIC, ORR, ORN, EOR, BSL, BIT, BIF -/
  | vecLogic (q u : BitVec 1) (size : BitVec 2) (rm rn rd : Reg)
  /-- DUP, INS, SMOV, UMOV -/
  | vecCopy (q op : BitVec 1) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : Reg)
  /-- DUP of an element to a scalar -/
  | vecToScalar (imm5 : BitVec 5) (rn rd : Reg)
  /-- CNT -/
  | vecCount (q : BitVec 1) (rn rd : Reg)
  /-- ADDV, SADDLV, UADDLV -/
  | vecAcross (q u : BitVec 1) (size : BitVec 2) (opcode : BitVec 5) (rn rd : Reg)
  /-- FMOV between a general and a vector register -/
  | fmovGeneral (sf : BitVec 1) (ftype : BitVec 2) (top toVec : BitVec 1) (rn rd : Reg)
  /-- FMOV between vector registers -/
  | fmovReg (ftype : BitVec 2) (rn rd : Reg)
  -- Floating-point numbers
  /-- FABS, FNEG, FSQRT, FCVT, FRINTN, FRINTP, FRINTM, FRINTZ, FRINTA, FRINTX, FRINTI -/
  | floatUnary (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : Reg)
  /-- FMUL, FDIV, FADD, FSUB, FMAX, FMIN, FMAXNM, FMINNM, FNMUL -/
  | floatBinary (ftype : BitVec 2) (rm : Reg) (opcode : BitVec 4) (rn rd : Reg)
  /-- FMADD, FMSUB, FNMADD, FNMSUB -/
  | floatMulAdd (ftype : BitVec 2) (o1 : BitVec 1) (rm : Reg) (o0 : BitVec 1) (ra rn rd : Reg)
  /-- FCMP, or FCMPE if `signals`, with a register or zero -/
  | floatCompare (ftype : BitVec 2) (rm rn : Reg) (signals zero : BitVec 1)
  /-- FCCMP, FCCMPE -/
  | floatCondCompare (ftype : BitVec 2) (rm : Reg) (cond : BitVec 4) (rn : Reg)
      (signals : BitVec 1) (nzcv : BitVec 4)
  /-- FCSEL -/
  | floatSelect (ftype : BitVec 2) (rm : Reg) (cond : BitVec 4) (rn rd : Reg)
  /-- FMOV of an immediate -/
  | floatImm (ftype : BitVec 2) (imm8 : BitVec 8) (rd : Reg)
  /-- FCVTNS, FCVTNU, FCVTPS, FCVTPU, FCVTMS, FCVTMU, FCVTZS, FCVTZU, FCVTAS, FCVTAU, SCVTF, UCVTF
  between a general and a vector register -/
  | floatInt (sf : BitVec 1) (ftype rmode : BitVec 2) (opcode : BitVec 3) (rn rd : Reg)
  deriving DecidableEq, Repr

end Arm64
