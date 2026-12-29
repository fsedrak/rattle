-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.Bitmask
public import Arm64.Float
public import Arm64.Instr
public import Arm64.Prog

/-! What each instruction means. PC still points at the instruction while it runs. -/

@[expose] public section
namespace Arm64
open Sem

/-! ## Registers -/

/-- The low `n` bits of register `r`, where 31 is zero. -/
def reg (n : Nat) (r : Reg) : Sem (BitVec n) := do return ((← get).get r).setWidth n

def regSp (n : Nat) (r : Reg) : Sem (BitVec n) := do return ((← get).getSp r).setWidth n

/-- A write to the low bits clears the others. -/
def setReg {n : Nat} (r : Reg) (v : BitVec n) : Sem Unit := modify (·.set r (v.setWidth 64))

def setRegSp {n : Nat} (r : Reg) (v : BitVec n) : Sem Unit := modify (·.setSp r (v.setWidth 64))

def vec (n : Nat) (r : Reg) : Sem (BitVec n) := do return ((← get).getV r).setWidth n

def setVec {n : Nat} (r : Reg) (v : BitVec n) : Sem Unit := modify (·.setV r (v.setWidth 128))

def setFlags (f : Flags) : Sem Unit := modify ({ · with flags := f })

def next : Sem Unit := modify fun s => { s with pc := s.pc + 4#64 }

/-- Goes to `offset` bytes from this instruction. -/
def jumpBy (offset : BitVec 64) : Sem Unit := modify fun s => { s with pc := s.pc + offset }

/-- Runs `f 64` or `f 32`, as `sf` says. -/
def sized (sf : BitVec 1) (f : Nat → Sem Unit) : Sem Unit := if sf = 1#1 then f 64 else f 32

/-! ## Arithmetic -/

/-- The sum and its flags. -/
def addWithCarry {n : Nat} (x y : BitVec n) (carry : Bool) : BitVec n × Flags :=
  let sum := x + y + (BitVec.ofBool carry).setWidth n
  let wide := x.setWidth (n + 1) + y.setWidth (n + 1) + (BitVec.ofBool carry).setWidth (n + 1)
  (sum, { n := sum.msb, z := sum == 0#n, c := wide.msb,
          v := x.msb == y.msb && sum.msb != x.msb })

/-- `x + y`, or `x - y` if `sub`. -/
def addSub {n : Nat} (sub : BitVec 1) (x y : BitVec n) : BitVec n × Flags :=
  if sub = 1#1 then addWithCarry x (~~~y) true else addWithCarry x y false

/-- The flags of a logical result. -/
def logicFlags {n : Nat} (x : BitVec n) : Flags := ⟨x.msb, x == 0#n, false, false⟩

/-- LSL, LSR, ASR, ROR -/
def shiftBy {n : Nat} (kind : BitVec 2) (x : BitVec n) (k : Nat) : BitVec n :=
  match kind with
  | 0#2 => x <<< k
  | 1#2 => x >>> k
  | 2#2 => x.sshiftRight k
  | _ => x.rotateRight k

/-- UXTB, UXTH, UXTW, UXTX, SXTB, SXTH, SXTW, SXTX, then a shift left. -/
def extend (n : Nat) (option : BitVec 3) (x : BitVec 64) (shift : Nat) : BitVec n :=
  let wide : BitVec 64 := match option with
    | 0#3 => (x.setWidth 8).setWidth 64
    | 1#3 => (x.setWidth 16).setWidth 64
    | 2#3 => (x.setWidth 32).setWidth 64
    | 4#3 => (x.setWidth 8).signExtend 64
    | 5#3 => (x.setWidth 16).signExtend 64
    | 6#3 => (x.setWidth 32).signExtend 64
    | _ => x
  (wide <<< shift).setWidth n

/-- AND, ORR, EOR, and AND again for ANDS -/
def logic {n : Nat} (opc : BitVec 2) (x y : BitVec n) : BitVec n :=
  match opc with
  | 1#2 => x ||| y
  | 2#2 => x ^^^ y
  | _ => x &&& y

/-- SMAX, UMAX, SMIN, UMIN -/
def minMax {n : Nat} (opc : BitVec 2) (x y : BitVec n) : BitVec n :=
  match opc with
  | 0#2 => if y.slt x then x else y
  | 1#2 => if y.ult x then x else y
  | 2#2 => if x.slt y then x else y
  | _ => if x.ult y then x else y

/-- Whether the flags meet a condition. -/
def holds (cond : BitVec 4) (f : Flags) : Bool :=
  let base := match cond.extractLsb' 1 3 with
    | 0#3 => f.z
    | 1#3 => f.c
    | 2#3 => f.n
    | 3#3 => f.v
    | 4#3 => f.c && !f.z
    | 5#3 => f.n == f.v
    | 6#3 => f.n == f.v && !f.z
    | _ => true
  if cond.getLsbD 0 && cond != 15#4 then !base else base

/-- The `size`-bit pieces of `x`, last first. -/
def reversePieces {n : Nat} (size : Nat) (x : BitVec n) : BitVec n :=
  (List.range (n / size)).foldl (init := 0#n) fun r i =>
    r ||| (((x >>> (size * i)).setWidth size).setWidth n <<< (n - size * (i + 1)))

/-- Reverses the bytes in each `size`-bit piece. -/
def reverseBytesIn {n : Nat} (size : Nat) (x : BitVec n) : BitVec n :=
  (List.range (n / size)).foldl (init := 0#n) fun r i =>
    r ||| ((reversePieces 8 ((x >>> (size * i)).setWidth size)).setWidth n <<< (size * i))

def leadingZeros {n : Nat} (x : BitVec n) : Nat :=
  ((List.range n).find? fun i => x.getMsbD i).getD n

def trailingZeros {n : Nat} (x : BitVec n) : Nat :=
  ((List.range n).find? fun i => x.getLsbD i).getD n

def unaryResult {n : Nat} (opcode : BitVec 6) (x : BitVec n) : BitVec n :=
  match opcode with
  | 0#6 => reversePieces 1 x
  | 1#6 => reverseBytesIn 16 x
  | 2#6 => reverseBytesIn 32 x
  | 3#6 => reversePieces 8 x
  | 4#6 => .ofNat n (leadingZeros x)
  | 5#6 => .ofNat n (leadingZeros (x ^^^ x.sshiftRight 1) - 1)
  | 6#6 => .ofNat n (trailingZeros x)
  | 7#6 => .ofNat n ((List.range n).countP fun i => x.getLsbD i)
  | _ => if x.msb then -x else x

/-- Division by zero gives zero. The least number divided by -1 gives itself. -/
def binaryResult {n : Nat} (opcode : BitVec 6) (x y : BitVec n) : BitVec n :=
  match opcode with
  | 2#6 => if y = 0#n then 0#n else x / y
  | 3#6 => x.sdiv y
  | 8#6 | 9#6 | 10#6 | 11#6 => shiftBy (opcode.setWidth 2) x (y.toNat % n)
  | _ => minMax (opcode.setWidth 2) x y

/-- The high half of a product, and the products of halves -/
def longMultiply (op31 : BitVec 3) (o0 : BitVec 1) (a x y : BitVec 64) : BitVec 64 :=
  let signed := !op31.getLsbD 2
  let half (v : BitVec 64) : BitVec 64 :=
    if signed then (v.setWidth 32).signExtend 64 else (v.setWidth 32).setWidth 64
  let whole (v : BitVec 64) : BitVec 128 := if signed then v.signExtend 128 else v.setWidth 128
  if op31.getLsbD 1 then (whole x * whole y).extractLsb' 64 64
  else if o0 = 1#1 then a - half x * half y else a + half x * half y

/-- SBFM, BFM, UBFM: moves a run of bits of `x` to the bottom, or from the bottom up. The rest is
the sign, `old`, or zero. -/
def moveBits {n : Nat} (opc : BitVec 2) (immr imms : Nat) (x old : BitVec n) : BitVec n :=
  let len := if immr ≤ imms then imms - immr + 1 else imms + 1
  let run := if immr ≤ imms then x >>> immr else x
  let to := if immr ≤ imms then 0 else n - immr
  let mask := BitVec.allOnes n >>> (n - len)
  match opc with
  | 0#2 => ((run <<< (n - len)).sshiftRight (n - len)) <<< to
  | 1#2 => (old &&& ~~~(mask <<< to)) ||| ((run &&& mask) <<< to)
  | _ => (run &&& mask) <<< to

/-! ## Memory -/

/-- The model leaves out addresses with a top byte, which processors may ignore. -/
def untagged (a : Addr) : Sem Unit := if a.extractLsb' 56 8 = 0#8 then pure () else exit .stuck

/-- The address in a base register. A prefetch never faults. -/
def base (rn : Reg) (prefetch : Bool := false) : Sem Addr := do
  let a ← regSp 64 rn
  if rn = 31#5 ∧ prefetch = false ∧ a.extractLsb' 0 4 ≠ 0#4 then exit .spAlignment else pure a

/-- Atomic and ordered accesses must lie within 16 aligned bytes. -/
def together (a : Addr) (bytes : Nat) : Sem Unit :=
  if (a.extractLsb' 0 4).toNat + bytes ≤ 16 then pure () else exit (.alignment a)

def load (a : Addr) (bytes : Nat) (order : Order := {}) : Sem (BitVec (8 * bytes)) := do
  untagged a
  request (.load a bytes order)

def store (a : Addr) (bytes : Nat) (v : BitVec (8 * bytes)) (order : Order := {}) : Sem Unit := do
  untagged a
  request (.store a bytes v order)

/-- What a load or store does with `rt`. -/
inductive Access
  | store
  | load
  /-- Extends the sign to `width` bits. -/
  | loadSigned (width : Nat)
  | prefetch

def Access.isPrefetch : Access → Bool
  | prefetch => true
  | _ => false

/-- Moves `bytes` bytes between memory and `rt`. -/
def transfer (kind : Access) (v : BitVec 1) (bytes : Nat) (a : Addr) (rt : Reg)
    (order : Order := {}) : Sem Unit :=
  match kind with
  | .store => do
    if v = 1#1 then store a bytes (← vec (8 * bytes) rt) order
    else store a bytes (← reg (8 * bytes) rt) order
  | .load => do
    let x ← load a bytes order
    if v = 1#1 then setVec rt x else setReg rt x
  | .loadSigned width => do setReg rt ((← load a bytes order).signExtend width)
  | .prefetch => pure ()

/-- What `size`, `v` and `opc` ask for, and the base-2 logarithm of the bytes. -/
def accessOf (size : BitVec 2) (v : BitVec 1) (opc : BitVec 2) : Access × Nat :=
  if v = 1#1 then
    (if opc.getLsbD 0 then .load else .store, if opc.getLsbD 1 then 4 else size.toNat)
  else
    let kind := match opc with
      | 0#2 => .store
      | 1#2 => .load
      | 2#2 => if size = 3#2 then .prefetch else .loadSigned 64
      | _ => .loadSigned 32
    (kind, size.toNat)

/-- The address that an access uses, and the one that writeback leaves. `mode` is 1 after the
access, 3 before it, and otherwise there is none. -/
def writeback (mode : BitVec 2) (rn : Reg) (a offset : Addr) (access : Addr → Sem Unit) :
    Sem Unit := do
  access (if mode = 1#2 then a else a + offset)
  if mode = 1#2 ∨ mode = 3#2 then setRegSp rn (a + offset) else pure ()

def atomicResult {n : Nat} (o3 : BitVec 1) (opc : BitVec 3) (operand old : BitVec n) : BitVec n :=
  if o3 = 1#1 then operand else
    match opc with
    | 0#3 => old + operand
    | 1#3 => old &&& ~~~operand
    | 2#3 => old ^^^ operand
    | 3#3 => old ||| operand
    | 4#3 => minMax 0#2 old operand
    | 5#3 => minMax 2#2 old operand
    | 6#3 => minMax 1#2 old operand
    | _ => minMax 3#2 old operand

/-! ## Vectors -/

/-- The low half of `x`, with zeros above, unless `q`. -/
def half (q : BitVec 1) (x : BitVec 128) : BitVec 128 :=
  if q = 1#1 then x else (x.setWidth 64).setWidth 128

def vecLogicResult (u : BitVec 1) (size : BitVec 2) (d n m : BitVec 128) : BitVec 128 :=
  match u ++ size with
  | 0#3 => n &&& m
  | 1#3 => n &&& ~~~m
  | 2#3 => n ||| m
  | 3#3 => n ||| ~~~m
  | 4#3 => n ^^^ m
  | 5#3 => m ^^^ ((m ^^^ n) &&& d)
  | 6#3 => d ^^^ ((d ^^^ n) &&& m)
  | _ => d ^^^ ((d ^^^ n) &&& ~~~m)

/-- Element `i` of `x`, of `w` bits -/
def lane {n : Nat} (x : BitVec n) (w i : Nat) : BitVec w := x.extractLsb' (w * i) w

def setLane (x : BitVec 128) (i : Nat) {w : Nat} (e : BitVec w) : BitVec 128 :=
  (x &&& ~~~((BitVec.allOnes w).setWidth 128 <<< (w * i))) ||| (e.setWidth 128 <<< (w * i))

def dup {w : Nat} (e : BitVec w) : BitVec 128 :=
  (List.range (128 / w)).foldl (init := 0#128) fun x i => setLane x i e

/-- The sum of the lanes of `w` bits in the low `total` bits of `x`, each extended to `n` bits. -/
def sumLanes (signed : Bool) (x : BitVec 128) (total w n : Nat) : BitVec n :=
  (List.range (total / w)).foldl (init := 0#n) fun sum i =>
    sum + if signed then (lane x w i).signExtend n else (lane x w i).setWidth n

/-- The base-2 logarithm of the bytes of an element, and its number, from `imm5`. -/
def laneOf (imm5 : BitVec 5) : Nat × Nat :=
  let size := trailingZeros imm5
  (size, imm5.toNat / 2 ^ (size + 1))

def execVecCopy (q op : BitVec 1) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : Reg) :
    Sem Unit := do
  let (size, i) := laneOf imm5
  let w := 8 * 2 ^ size
  let n ← vec 128 rn
  if op = 1#1 then
    setVec rd (setLane (← vec 128 rd) i (lane n w (imm4.toNat / 2 ^ size)))
  else match imm4 with
    | 0#4 => setVec rd (half q (dup (lane n w i)))
    | 1#4 => setVec rd (half q (dup (← reg w rn)))
    | 3#4 => setVec rd (setLane (← vec 128 rd) i (← reg w rn))
    | 5#4 => sized q fun width => setReg rd ((lane n w i).signExtend width)
    | _ => setReg rd (lane n w i)

/-! ## Floating-point numbers -/

def formatOf (ftype : BitVec 2) : Format := if ftype = 1#2 then .double else .single

/-- The bits of a number in a vector register. -/
def float (f : Format) (r : Reg) : Sem Nat := do return (← vec f.bits r).toNat

def setFloat (f : Format) (r : Reg) (a : Nat) : Sem Unit := setVec r (.ofNat f.bits a)

def floatUnaryFormat (f : Format) (opcode : BitVec 6) : Format :=
  if opcode = 4#6 then .single else if opcode = 5#6 then .double else f

def floatUnaryResult (f : Format) (opcode : BitVec 6) (a : Nat) : Nat :=
  match opcode with
  | 1#6 => Fp.size f a
  | 2#6 => Fp.negate f a
  | 3#6 => Fp.sqrt f a
  | 4#6 => Fp.convert f .single a
  | 5#6 => Fp.convert f .double a
  | 9#6 => Fp.toWhole f .up a
  | 10#6 => Fp.toWhole f .down a
  | 11#6 => Fp.toWhole f .towardZero a
  | 12#6 => Fp.toWhole f .tiesAway a
  | _ => Fp.toWhole f .tiesEven a

def floatBinaryResult (f : Format) (opcode : BitVec 4) (a b : Nat) : Nat :=
  match opcode with
  | 0#4 => Fp.mul f a b
  | 1#4 => Fp.div f a b
  | 2#4 => Fp.add f a b
  | 3#4 => Fp.sub f a b
  | 4#4 => Fp.greatest f a b
  | 5#4 => Fp.least f a b
  | 6#4 => Fp.preferNumber f (Fp.greatest f) a b
  | 7#4 => Fp.preferNumber f (Fp.least f) a b
  | _ => Fp.negate f (Fp.mul f a b)

/-- C and V are set if one is a NaN. -/
def floatFlags (f : Format) (a b : Nat) : Flags :=
  if Fp.isNaN f a || Fp.isNaN f b then ⟨false, false, true, true⟩
  else if Fp.equal f a b then ⟨false, true, true, false⟩
  else if Fp.less f a b then ⟨true, false, false, false⟩
  else ⟨false, false, true, false⟩

/-- How a conversion to an integer rounds. -/
def roundingOf (rmode : BitVec 2) (opcode : BitVec 3) : Fp.Rounding :=
  if opcode.getLsbD 2 then .tiesAway
  else match rmode with
    | 0#2 => .tiesEven
    | 1#2 => .up
    | 2#2 => .down
    | _ => .towardZero

/-! ## Instructions -/

/-- `exec` for an instruction that goes on to the next one. -/
def execPlain : Instr → Sem Unit
  | .adr page lo hi rd => do
    let pc := (← get).pc
    if page = 1#1 then
      setReg rd ((pc &&& ~~~0xFFF#64) + ((hi ++ lo).signExtend 64 <<< 12))
    else setReg rd (pc + (hi ++ lo).signExtend 64)
  | .addSubImm sf op s sh imm rn rd => sized sf fun n => do
    let y : BitVec n := imm.setWidth n <<< (if sh = 1#1 then 12 else 0)
    let (r, f) := addSub op (← regSp n rn) y
    if s = 1#1 then
      setReg rd r
      setFlags f
    else setRegSp rd r
  | .minMaxImm sf opc imm rn rd => sized sf fun n => do
    let y := if opc.getLsbD 0 then imm.setWidth n else imm.signExtend n
    setReg rd (minMax opc (← reg n rn) y)
  | .logicImm sf opc n immr imms rn rd => sized sf fun w => do
    let r := logic opc (← reg w rn) (((bitmask n immr imms).getD 0#64).setWidth w)
    if opc = 3#2 then
      setReg rd r
      setFlags (logicFlags r)
    else setRegSp rd r
  | .moveWide sf opc hw imm rd => sized sf fun n => do
    let shift := 16 * hw.toNat
    let x : BitVec n := imm.setWidth n <<< shift
    match opc with
    | 0#2 => setReg rd (~~~x)
    | 2#2 => setReg rd x
    | _ => setReg rd (((← reg n rd) &&& ~~~(0xFFFF#n <<< shift)) ||| x)
  | .bitfield sf opc immr imms rn rd => sized sf fun n => do
    setReg rd (moveBits opc immr.toNat imms.toNat (← reg n rn) (← reg n rd))
  | .extract sf rm imms rn rd => sized sf fun n => do
    setReg rd ((((← reg n rn) ++ (← reg n rm)) >>> imms.toNat).setWidth n)
  | .logicReg sf opc shift inv rm imm rn rd => sized sf fun n => do
    let m := shiftBy shift (← reg n rm) imm.toNat
    let r := logic opc (← reg n rn) (if inv = 1#1 then ~~~m else m)
    setReg rd r
    if opc = 3#2 then setFlags (logicFlags r) else pure ()
  | .addSubReg sf op s shift rm imm rn rd => sized sf fun n => do
    let (r, f) := addSub op (← reg n rn) (shiftBy shift (← reg n rm) imm.toNat)
    setReg rd r
    if s = 1#1 then setFlags f else pure ()
  | .addSubExt sf op s rm option imm rn rd => sized sf fun n => do
    let (r, f) := addSub op (← regSp n rn) (extend n option (← reg 64 rm) imm.toNat)
    if s = 1#1 then
      setReg rd r
      setFlags f
    else setRegSp rd r
  | .addSubCarry sf op s rm rn rd => sized sf fun n => do
    let y ← reg n rm
    let (r, f) := addWithCarry (← reg n rn) (if op = 1#1 then ~~~y else y) (← get).flags.c
    setReg rd r
    if s = 1#1 then setFlags f else pure ()
  | .condCompare sf op rm cond imm rn nzcv => sized sf fun n => do
    if holds cond (← get).flags then
      let y ← if imm = 1#1 then pure (rm.setWidth n) else reg n rm
      setFlags (addSub op (← reg n rn) y).2
    else setFlags (.ofBits nzcv)
  | .condSelect sf op rm cond o2 rn rd => sized sf fun n => do
    let x ← reg n rn
    let y ← reg n rm
    if holds cond (← get).flags then setReg rd x
    else
      let y := if op = 1#1 then ~~~y else y
      setReg rd (if o2 = 1#1 then y + 1#n else y)
  | .unary sf opcode rn rd => sized sf fun n => do setReg rd (unaryResult opcode (← reg n rn))
  | .binary sf rm opcode rn rd => sized sf fun n => do
    setReg rd (binaryResult opcode (← reg n rn) (← reg n rm))
  | .multiply sf op31 rm o0 ra rn rd =>
    if op31 = 0#3 then sized sf fun n => do
      let product := (← reg n rn) * (← reg n rm)
      let a ← reg n ra
      setReg rd (if o0 = 1#1 then a - product else a + product)
    else do setReg rd (longMultiply op31 o0 (← reg 64 ra) (← reg 64 rn) (← reg 64 rm))
  | .hint _ => pure ()
  | .barrier crm op2 => request (.barrier crm op2)
  | .loadLiteral opc v imm rt => do
    let a := (← get).pc + (imm ++ 0b00#2).signExtend 64
    if v = 1#1 then transfer .load v (4 * 2 ^ opc.toNat) a rt
    else match opc with
      | 0#2 => transfer .load v 4 a rt
      | 1#2 => transfer .load v 8 a rt
      | 2#2 => transfer (.loadSigned 64) v 4 a rt
      | _ => pure ()
  | .pair opc v mode l imm rt2 rn rt => do
    let bytes := if v = 1#1 then 4 * 2 ^ opc.toNat else if opc = 2#2 then 8 else 4
    let kind : Access :=
      if l = 0#1 then .store else if v = 0#1 ∧ opc = 1#2 then .loadSigned 64 else .load
    writeback mode rn (← base rn) (imm.signExtend 64 * .ofNat 64 bytes) fun a => do
      transfer kind v bytes a rt
      transfer kind v bytes (a + .ofNat 64 bytes) rt2
  | .memImm9 size v opc imm mode rn rt => do
    let (kind, log) := accessOf size v opc
    writeback mode rn (← base rn kind.isPrefetch) (imm.signExtend 64) fun a => transfer kind v (2 ^ log) a rt
  | .memReg size v opc rm option s rn rt => do
    let (kind, log) := accessOf size v opc
    let offset := extend 64 option (← reg 64 rm) (if s = 1#1 then log else 0)
    transfer kind v (2 ^ log) ((← base rn kind.isPrefetch) + offset) rt
  | .memImm12 size v opc imm rn rt => do
    let (kind, log) := accessOf size v opc
    transfer kind v (2 ^ log) ((← base rn kind.isPrefetch) + (imm.setWidth 64 <<< log)) rt
  | .ordered size l rn rt => do
    let a ← base rn
    together a (2 ^ size.toNat)
    if l = 1#1 then transfer .load 0#1 (2 ^ size.toNat) a rt { acquire := true }
    else transfer .store 0#1 (2 ^ size.toNat) a rt { release := true }
  | .loadAcquirePc size rn rt => do
    let a ← base rn
    together a (2 ^ size.toNat)
    transfer .load 0#1 (2 ^ size.toNat) a rt { acquire := true, weak := true }
  | .orderedImm9 size opc imm rn rt => do
    let (kind, log) := accessOf size 0#1 opc
    let a := (← base rn) + imm.signExtend 64
    together a (2 ^ log)
    transfer kind 0#1 (2 ^ log) a rt
      (if opc = 0#2 then { release := true } else { acquire := true, weak := true })
  | .atomic size acq rel rs o3 opc rn rt => do
    let bytes := 2 ^ size.toNat
    let x ← reg (8 * bytes) rs
    let a ← base rn
    untagged a
    together a bytes
    let old ← request (.modify a bytes (atomicResult o3 opc x)
      { acquire := acq = 1#1 ∧ rt ≠ 31#5, release := rel = 1#1 })
    setReg rt old
  | .compareSwap size l rs o0 rn rt => do
    let bytes := 2 ^ size.toNat
    let expected ← reg (8 * bytes) rs
    let x ← reg (8 * bytes) rt
    let a ← base rn
    untagged a
    together a bytes
    let old ← request (.modify a bytes (fun old => if old = expected then x else old)
      { acquire := l = 1#1, release := o0 = 1#1 })
    setReg rs old
  | .vecImm q op abc cmode defgh rd => do
    let imm := vecImmediate op cmode (abc ++ defgh)
    let both := imm ++ imm
    -- ORR and BIC change the register. The others set it.
    let changes := cmode.getLsbD 0 && cmode.extractLsb' 2 2 != 3#2
    let r ← if changes then do
        let d ← vec 128 rd
        pure (if op = 1#1 then d &&& ~~~both else d ||| both)
      else pure (if op = 1#1 ∧ cmode.extractLsb' 1 3 ≠ 7#3 then ~~~both else both)
    setVec rd (half q r)
  | .vecLogic q u size rm rn rd => do
    setVec rd (half q (vecLogicResult u size (← vec 128 rd) (← vec 128 rn) (← vec 128 rm)))
  | .vecCopy q op imm5 imm4 rn rd => execVecCopy q op imm5 imm4 rn rd
  | .vecToScalar imm5 rn rd => do
    let (size, i) := laneOf imm5
    setVec rd (lane (← vec 128 rn) (8 * 2 ^ size) i)
  | .vecCount q rn rd => do
    let x ← vec 128 rn
    setVec rd <| half q <| (List.range 16).foldl (init := 0#128) fun r i =>
      setLane r i (unaryResult 7#6 (lane x 8 i))
  | .vecAcross q u size opcode rn rd => do
    let w := 8 * 2 ^ size.toNat
    let long := opcode = 3#5
    setVec rd (sumLanes (long ∧ u = 0#1) (← vec 128 rn) (if q = 1#1 then 128 else 64) w
      (if long then 2 * w else w))
  | .fmovGeneral sf _ top toVec rn rd =>
    if top = 1#1 then
      if toVec = 1#1 then do setVec rd (setLane (← vec 128 rd) 1 (← reg 64 rn))
      else do setReg rd (lane (← vec 128 rn) 64 1)
    else sized sf fun n => do
      if toVec = 1#1 then setVec rd (← reg n rn) else setReg rd (← vec n rn)
  | .fmovReg ftype rn rd => do
    if ftype = 1#2 then setVec rd (← vec 64 rn) else setVec rd (← vec 32 rn)
  | .floatUnary ftype opcode rn rd => do
    let f := formatOf ftype
    setFloat (floatUnaryFormat f opcode) rd (floatUnaryResult f opcode (← float f rn))
  | .floatBinary ftype rm opcode rn rd => do
    let f := formatOf ftype
    setFloat f rd (floatBinaryResult f opcode (← float f rn) (← float f rm))
  | .floatMulAdd ftype o1 rm o0 ra rn rd => do
    let f := formatOf ftype
    let a ← float f ra
    let n ← float f rn
    setFloat f rd (Fp.mulAdd f (if o1 = 1#1 then Fp.negate f a else a)
      (if o0 ≠ o1 then Fp.negate f n else n) (← float f rm))
  | .floatCompare ftype rm rn _ zero => do
    let f := formatOf ftype
    let y ← if zero = 1#1 then pure 0 else float f rm
    setFlags (floatFlags f (← float f rn) y)
  | .floatCondCompare ftype rm cond rn _ nzcv => do
    let f := formatOf ftype
    if holds cond (← get).flags then setFlags (floatFlags f (← float f rn) (← float f rm))
    else setFlags (.ofBits nzcv)
  | .floatSelect ftype rm cond rn rd => do
    let f := formatOf ftype
    setFloat f rd (← float f (if holds cond (← get).flags then rn else rm))
  | .floatImm ftype imm rd => setFloat (formatOf ftype) rd (Fp.immediate (formatOf ftype) imm)
  | .floatInt sf ftype rmode opcode rn rd => sized sf fun n => do
    let f := formatOf ftype
    let signed := opcode.getLsbD 0 == false
    if opcode.extractLsb' 1 2 = 1#2 then
      let x ← reg n rn
      let negative := signed && x.msb
      setFloat f rd (Fp.ofInt f negative (if negative then -x else x).toNat)
    else setReg rd (Fp.toInt f (roundingOf rmode opcode) signed n (← float f rn))
  | .branch .. | .branchCond .. | .compareBranch .. | .testBranch .. | .branchReg .. | .svc _
  | .brk _ => exit .stuck

/-- What `i` does, at the address in PC. -/
def exec : Instr → Sem Unit
  | .branch link imm => do
    if link = 1#1 then setReg 30#5 ((← get).pc + 4#64) else pure ()
    jumpBy ((imm ++ 0b00#2).signExtend 64)
  | .branchCond imm _ cond => do
    if holds cond (← get).flags then jumpBy ((imm ++ 0b00#2).signExtend 64) else next
  | .compareBranch sf op imm rt => sized sf fun n => do
    if ((← reg n rt) == 0#n) != (op == 1#1) then jumpBy ((imm ++ 0b00#2).signExtend 64) else next
  | .testBranch b5 op b40 imm rt => do
    if (← reg 64 rt).getLsbD (b5 ++ b40).toNat == (op == 1#1) then
      jumpBy ((imm ++ 0b00#2).signExtend 64)
    else next
  | .branchReg opc rn => do
    let target ← reg 64 rn
    if opc = 1#2 then setReg 30#5 ((← get).pc + 4#64) else pure ()
    modify ({ · with pc := target })
  | .svc imm => exit (.svc imm)
  | .brk imm => exit (.brk imm)
  | i => do
    execPlain i
    next

end Arm64
