-- SPDX-License-Identifier: Apache-2.0
import Arm64.Machine

/-! Tests of the model against a processor (`gen`, `check`) and against real programs (`cover`).
`../test/run.sh` runs them. The layout of cases and results is that of `../test/run.c`. -/

open Arm64

/-! ## Random cases -/

structure Rng where
  state : UInt64

/-- SplitMix64 -/
def next64 : StateM Rng UInt64 := modifyGet fun g =>
  let s : UInt64 := g.state + 0x9E3779B97F4A7C15
  let z : UInt64 := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z : UInt64 := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), Rng.mk s)

def below (n : Nat) : StateM Rng Nat := do return (← next64).toNat % n

/-- Random bits, or a number at which instructions change their behaviour. -/
def value : StateM Rng UInt64 := do
  let r ← next64
  match ← below 12 with
  | 0 => return 0
  | 1 => return 0 - 1
  | 2 => return r % 70
  | 3 => return 0 - r % 70
  | 4 => return (1 : UInt64) <<< (r % 64)
  | 5 => return ((1 : UInt64) <<< (r % 64)) - 1
  | 6 => return 0x8000000000000000 + r % 3 - 1
  | 7 => return 0x80000000 + r % 3 - 1
  | 8 => return r % 0x100000000
  | _ => return r

/-- The bits of a number for floating-point instructions: a special one, a small whole number or half of
one, one near 1, one near the ends of the range or of the integers, or any. -/
def floatValue (f : Format) : StateM Rng UInt64 := do
  let r := (← next64).toNat
  let fraction := (← next64).toNat % f.hidden
  let bias := 2 ^ (f.bits - f.digits - 1) - 1
  let near (exponent spread : Nat) : Nat := (exponent + r / 2 % spread - spread / 2) * f.hidden
  let sparse := if r / 1024 % 2 = 0 then fraction else f.hidden - f.hidden / 2 ^ (r / 2048 % 8)
  let size ← match ← below 12 with
    | 0 => pure (#[0, 1, f.hidden - 1, f.hidden, f.infinity, f.infinity - 1, f.infinity + 1,
        f.noNumber, f.noNumber + fraction / 2, f.infinity + 1 + fraction / 2][r / 2 % 10]!)
    | 1 | 2 => pure (Fp.ofInt f false (r / 2 % 20))
    | 3 => pure (Fp.div f (Fp.ofInt f false (r / 2 % 40)) (Fp.ofInt f false 2))
    | 4 => pure (near bias 4 + sparse)
    | 5 => pure (near bias 60 + sparse)
    | 6 => pure (near (bias + f.digits) 6 + sparse)
    | 7 => pure (near (bias + #[31, 32, 63, 64][(← below 4)]!) 4 + sparse)
    | 8 => pure (r / 2 % 4 * f.hidden + fraction)
    | 9 => pure (f.infinity - (r / 2 % 4 + 1) * f.hidden + sparse)
    | 10 => pure (r / 2 % 2 ^ 6)
    | _ => pure (r / 2 % f.sign)
  return .ofNat (Fp.withSign f (r % 2 = 1) size)

/-- The format of the numbers that an instruction takes. -/
def formatIn : Instr → Option Format
  | .floatUnary ft .. | .floatBinary ft .. | .floatMulAdd ft .. | .floatCompare ft ..
  | .floatCondCompare ft .. | .floatSelect ft .. | .floatInt _ ft .. => some (formatOf ft)
  | _ => none

/-- The fixed bits of each class, as in `classify`. SVC and BRK are left out. -/
def classes : Array (String × UInt64 × UInt64) := #[
  ("adr", 0x1F000000, 0x10000000), ("addSubImm", 0x1F800000, 0x11000000),
  ("minMaxImm", 0x7FF00000, 0x11C00000), ("logicImm", 0x1F800000, 0x12000000),
  ("moveWide", 0x1F800000, 0x12800000), ("bitfield", 0x1F800000, 0x13000000),
  ("extract", 0x7FA00000, 0x13800000), ("logicReg", 0x1F000000, 0x0A000000),
  ("addSubReg", 0x1F200000, 0x0B000000), ("addSubExt", 0x1FE00000, 0x0B200000),
  ("addSubCarry", 0x1FE0FC00, 0x1A000000), ("condCompare", 0x3FE00410, 0x3A400000),
  ("condSelect", 0x3FE00800, 0x1A800000), ("unary", 0x7FFF0000, 0x5AC00000),
  ("binary", 0x7FE00000, 0x1AC00000), ("multiply", 0x7F000000, 0x1B000000),
  ("branch", 0x7C000000, 0x14000000), ("branchCond", 0xFF000000, 0x54000000),
  ("compareBranch", 0x7E000000, 0x34000000), ("testBranch", 0x7E000000, 0x36000000),
  ("branchReg", 0xFF9FFC1F, 0xD61F0000), ("hint", 0xFFFFF01F, 0xD503201F),
  ("barrier", 0xFFFFF01F, 0xD503301F), ("loadLiteral", 0x3B000000, 0x18000000),
  ("pair", 0x3A000000, 0x28000000), ("memImm9", 0x3B200000, 0x38000000),
  ("memReg", 0x3B200C00, 0x38200800), ("memImm12", 0x3B000000, 0x39000000),
  ("ordered", 0x3FBFFC00, 0x089FFC00), ("loadAcquirePc", 0x3FFFFC00, 0x38BFC000),
  ("orderedImm9", 0x3F200C00, 0x19000000), ("atomic", 0x3F200C00, 0x38200000),
  ("compareSwap", 0x3FA07C00, 0x08A07C00), ("vecImm", 0x9FF80C00, 0x0F000400),
  ("vecLogic", 0x9F20FC00, 0x0E201C00), ("vecCopy", 0x9FE08400, 0x0E000400),
  ("vecToScalar", 0xFFE0FC00, 0x5E000400), ("vecCount", 0xBFFFFC00, 0x0E205800), ("vecAcross", 0x9F3E0C00, 0x0E300800),
  ("fmovGeneral", 0x7F36FC00, 0x1E260000), ("fmovReg", 0xFF3FFC00, 0x1E204000),
  ("floatUnary", 0xFF207C00, 0x1E204000), ("floatBinary", 0xFF200C00, 0x1E200800),
  ("floatMulAdd", 0xFF000000, 0x1F000000), ("floatCompare", 0xFF20FC07, 0x1E202000),
  ("floatCondCompare", 0xFF200C00, 0x1E200400), ("floatSelect", 0xFF200C00, 0x1E200C00),
  ("floatImm", 0xFF201FE0, 0x1E201000), ("floatInt", 0x7F20FC00, 0x1E200000)]

def codeBase : Nat := 0x10000000000
def dataBase : Nat := 0x20000000000
def pageBytes : Nat := 16384
def windowBytes : Nat := 256
def window : Nat := dataBase + pageBytes - windowBytes

/-- The address of the instruction of case `i`. -/
def pcOf (i : Nat) : Nat := codeBase + 4 * (16 * (64 + i) + 4)

structure Case where
  word : BitVec 32
  x : Array UInt64
  flags : UInt64
  /-- Two halves for each register, low first. -/
  v : Array UInt64
  mem : ByteArray

/-- macOS keeps X18 for itself. -/
def usesX18 (w : BitVec 32) : Bool := [0, 5, 10, 16].any fun i => w.extractLsb' i 5 == 18#5

/-- Writes `imm` over the bits of `w` from `lo`. -/
def patch (w : BitVec 32) (lo len : Nat) (imm : Int) : BitVec 32 :=
  (w &&& ~~~((BitVec.allOnes len).setWidth 32 <<< lo)) |||
    ((BitVec.ofInt len imm).setWidth 32 <<< lo)

/-- An offset in words to a BRK near the instruction, never to itself. -/
def landing : StateM Rng Int := do
  let slot : Int := (← below 80) - 40
  return 16 * slot + (← below 3) + (if (← below 2) = 0 then -4 else 1)

instance : Inhabited Instr := ⟨.hint 0#7⟩

mutual
partial def randomWord (mask val : UInt64) : StateM Rng (BitVec 32 × Instr) := do
  let w := BitVec.ofNat 32 (val ||| ((← next64) &&& ~~~mask)).toNat
  let w ← match classify w with
    | some (.branch ..) => pure (patch w 0 26 (← landing))
    | some (.branchCond ..) | some (.compareBranch ..) => pure (patch w 5 19 (← landing))
    | some (.testBranch ..) => pure (patch w 5 14 (← landing))
    | some (.loadLiteral ..) => pure (patch w 5 19 (4 + (← below 5)))
    | _ => pure w
  finishWord mask val w

partial def finishWord (mask val : UInt64) (w : BitVec 32) : StateM Rng (BitVec 32 × Instr) := do
  match decode w with
  | some i => if usesX18 w then randomWord mask val else return (w, i)
  | none => randomWord mask val
end

/-- Points the base register at the window, or near its end, and keeps offsets small. -/
def aim (i : Instr) (x : Array UInt64) : StateM Rng (Array UInt64) := do
  let small : StateM Rng UInt64 := do return (← next64) % 256 - 128
  -- The offset that is added to the base, and the logarithm of the alignment to prefer.
  let (rn, offset, log) : Reg × UInt64 × Nat := match i with
    | .pair opc v mode _ imm _ rn _ =>
      let bytes := if v = 1#1 then 4 * 2 ^ opc.toNat else if opc = 2#2 then 8 else 4
      (rn, if mode = 1#2 then 0 else ⟨imm.signExtend 64 * .ofNat 64 bytes⟩, 3)
    | .memImm9 size _ _ imm mode rn _ =>
      (rn, if mode = 1#2 then 0 else ⟨imm.signExtend 64⟩, size.toNat)
    | .memReg size _ _ _ _ _ rn _ => (rn, 0, size.toNat)
    | .memImm12 size v opc imm rn _ => (rn, .ofNat (imm.toNat <<< (accessOf size v opc).2), size.toNat)
    | .orderedImm9 size _ imm rn _ => (rn, ⟨imm.signExtend 64⟩, size.toNat)
    | .ordered size _ rn _ | .loadAcquirePc size rn _
    | .atomic size _ _ _ _ _ rn _ | .compareSwap size _ _ _ rn _ => (rn, 0, size.toNat)
    | _ => (0#5, 0, 99)
  if log = 99 then
    if let .branchReg _ rn := i then
      if rn = 31#5 then return x
      let slot := 16 * (← below 100) + (← below 4)
      let odd ← if (← below 10) = 0 then below 4 else pure 0
      return x.set! rn.toNat (.ofNat (codeBase + 4 * slot + odd))
    return x
  let mut x := x
  if let .memReg _ _ _ rm option s _ _ := i then
    if rm ≠ 31#5 then
      let offset ← small
      let offset := if s = 1#1 then offset % 16 else offset
      let high ← next64
      x := x.set! rm.toNat
        (if option.getLsbD 0 then offset else offset % 0x100000000 ||| (high <<< 32))
  let mut k : UInt64 := .ofNat (← below (windowBytes + 8))
  if (← below 2) = 0 then k := (k >>> UInt64.ofNat log) <<< UInt64.ofNat log
  if rn = 31#5 ∧ (← below 5) ≠ 0 then k := k &&& ~~~15
  -- One in 50 bases is anywhere.
  if (← below 50) = 0 then return x.set! rn.toNat ((← next64) >>> 8)
  return x.set! rn.toNat (UInt64.ofNat window + k - offset)

def Case.random (kind : Nat) : StateM Rng Case := do
  let (_, mask, val) := classes[kind % classes.size]!
  let (word, i) ← randomWord mask val
  let mut x : Array UInt64 := #[]
  for _ in [0:32] do x := x.push (← value)
  -- Equal operands, which flags and compare-and-swap look at.
  if (← below 6) = 0 then x := x.set! ((word.extractLsb' 16 5).toNat) x[(word.extractLsb' 5 5).toNat]!
  let mut mem := ByteArray.empty
  for _ in [0:windowBytes / 8] do
    let v ← value
    for b in [0:8] do mem := mem.push (v >>> (8 * .ofNat b)).toUInt8
  x ← aim i x
  if let .compareSwap size _ rs _ rn _ := i then
    if (← below 2) = 0 ∧ rs ≠ rn ∧ rs ≠ 31#5 then
      -- Make the comparison succeed.
      let a := x[rn.toNat]!.toNat
      if window ≤ a ∧ a + 8 ≤ window + windowBytes then
        let mut old : UInt64 := 0
        for b in [0:2 ^ size.toNat] do
          old := old ||| (mem.get! (a - window + b)).toUInt64 <<< (8 * .ofNat b)
        x := x.set! rs.toNat old
  let mut v : Array UInt64 := #[]
  for _ in [0:64] do
    v := v.push (← match formatIn i with
      | some f => floatValue f
      | none => value)
  -- Operands that are equal, opposite or next to each other
  if let some f := formatIn i then
    let a := v[2 * (word.extractLsb' 5 5).toNat]!.toNat
    match ← below 12 with
    | 0 => v := v.set! (2 * (word.extractLsb' 16 5).toNat) (.ofNat a)
    | 1 => v := v.set! (2 * (word.extractLsb' 16 5).toNat) (.ofNat (Fp.negate f a))
    | 2 => v := v.set! (2 * (word.extractLsb' 16 5).toNat) (.ofNat (a + 1))
    | 3 =>
      -- An addend that takes away nearly all of the product
      let b := v[2 * (word.extractLsb' 16 5).toNat]!.toNat
      v := v.set! (2 * (word.extractLsb' 10 5).toNat) (.ofNat (Fp.negate f (Fp.mul f a b)))
    | _ => pure ()
  return ⟨word, x, (← next64) % 16, v, mem⟩

/-! ## Files -/

def put (b : ByteArray) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (v >>> (8 * .ofNat i)).toUInt8) b

def Case.write (c : Case) (b : ByteArray) : ByteArray :=
  let b := put b (.ofNat c.word.toNat)
  let b := put (c.x.foldl put b) c.flags
  put (put (c.v.foldl put b ++ c.mem) 0) 0

def u64 (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun v k => v ||| (b.get! (i + k)).toUInt64 <<< (8 * .ofNat k)) 0

def u64s (b : ByteArray) (i n : Nat) : Array UInt64 := (Array.range n).map fun k => u64 b (i + 8 * k)

def caseBytes : Nat := 1056
def resultBytes : Nat := 1056

def Case.read (b : ByteArray) (i : Nat) : Case where
  word := .ofNat 32 (u64 b i).toNat
  x := u64s b (i + 8) 32
  flags := u64 b (i + 264)
  v := u64s b (i + 272) 64
  mem := b.extract (i + 784) (i + 784 + windowBytes)

/-! ## Comparison -/

def wide (v : Array UInt64) (r : Nat) : BitVec 128 := v[2 * r + 1]!.toBitVec ++ v[2 * r]!.toBitVec

/-- The state in which case `i` starts. -/
def Case.machine (c : Case) (i : Nat) : Machine where
  regs := ⟨.ofFn fun r => c.x[r]!.toBitVec, .ofFn fun r => wide c.v r, .ofNat 64 (pcOf i),
    .ofBits (.ofNat 4 c.flags.toNat)⟩
  mem := {
    byte := fun a =>
      let a := a.toNat
      let pc := pcOf i
      if window ≤ a ∧ a < window + windowBytes then (c.mem.get! (a - window)).toBitVec
      else if pc ≤ a ∧ a < pc + 4 then c.word.extractLsb' (8 * (a - pc)) 8
      else if pc + 16 ≤ a ∧ a < pc + 48 then (c.mem.get! (a - pc - 16)).toBitVec
      else 0#8
    perm := fun a =>
      let a := a.toNat
      let pc := pcOf i
      if dataBase ≤ a ∧ a < dataBase + pageBytes then ⟨true, true, false⟩
      else if pc - 16 ≤ a ∧ a < pc + 48 then ⟨true, false, true⟩
      else ⟨false, false, false⟩ }

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Whether the case writes only to the window, as the results show no other memory. -/
def Case.fits (c : Case) (i : Nat) : Bool :=
  match c.machine i |>.step with
  | .ok t => (List.range 1100).all fun k =>
      t.mem.byte (.ofNat 64 (window - 1100 + k)) == 0#8
  | _ => true

/-- The registers that a load which faults may already have changed. -/
def partly (w : BitVec 32) : List Reg :=
  match decode w with
  | some (.pair _ _ _ _ _ rt2 _ rt) => [rt, rt2]
  | _ => []

/-- What differs between the model and the processor, or nothing. -/
def differences (c : Case) (i : Nat) (b : ByteArray) (at_ : Nat) : List String := Id.run do
  let start := c.machine i
  if start.step matches .error (.exit .stuck) then return []
  let loose := if start.step matches .error (.dataAbort ..) then partly c.word else []
  let (expected, signals, name) : Machine × List Nat × String := match start.step with
    | .ok t => (t, [5, 10, 11], "goes on")
    | .error (.dataAbort ..) => (start, [10, 11], "data abort")
    | .error (.exit .spAlignment) => (start, [10], "SP alignment")
    | .error (.exit (.alignment _)) => (start, [10], "alignment")
    | .error e => (start, [], reprStr e)
  let mut bad : List String := []
  let signal := (u64 b (at_ + 272)).toNat
  unless signals.contains signal do bad := s!"signal {signal}, model {name}" :: bad
  for r in [0:32] do
    if r ≠ 18 ∧ ¬loose.contains (.ofNat 5 r) then
      let real := (u64 b (at_ + 8 * r)).toNat
      let ours := (expected.regs.x[r]!).toNat
      if real ≠ ours then
        bad := s!"x{r}: chip {hex real}, model {hex ours}, was {hex c.x[r]!.toNat}" :: bad
  let pc := (u64 b (at_ + 256)).toNat
  if pc ≠ expected.regs.pc.toNat then
    bad := s!"pc: chip {hex pc}, model {hex expected.regs.pc.toNat}, was {hex (pcOf i)}" :: bad
  let flags := (u64 b (at_ + 264)).toNat
  if flags ≠ expected.regs.flags.toBits.toNat then
    bad := s!"nzcv: chip {flags}, model {expected.regs.flags.toBits.toNat}, was {c.flags}" :: bad
  let v := u64s b (at_ + 288) 64
  for r in [0:32] do
    if wide v r ≠ expected.regs.v[r]! ∧ ¬loose.contains (.ofNat 5 r) then
      bad := s!"v{r}: chip {wide v r}, model {expected.regs.v[r]!}, was {wide c.v r}" :: bad
  if u64 b (at_ + 280) ≠ 0 ∧ c.fits i then bad := "wrote below the window" :: bad
  -- A store that fails part of the way may leave some bytes, which the model does not describe.
  if (start.step matches .ok _) then
    for k in [0:windowBytes] do
      let real := (b.get! (at_ + 800 + k)).toBitVec
      let ours := expected.mem.byte (.ofNat 64 (window + k))
      if real ≠ ours then bad := s!"byte {k}: chip {real}, model {ours}" :: bad
  return bad

def gen (path : String) (seed count : Nat) : IO Unit := do
  let mut g : Rng := ⟨.ofNat (seed * 1000003 + 12345)⟩
  let mut b := ByteArray.emptyWithCapacity (count * caseBytes)
  for i in [0:count] do
    let (c, g') := (Case.random (i + seed)).run g
    g := g'
    b := c.write b
  IO.FS.writeBinFile path b

def check (cases results : String) : IO UInt32 := do
  let a ← IO.FS.readBinFile cases
  let b ← IO.FS.readBinFile results
  let count := a.size / caseBytes
  if b.size ≠ count * resultBytes then throw (.userError "the results do not match the cases")
  let mut failed := 0
  let mut faults := 0
  let mut silent := 0
  for i in [0:count] do
    let c := Case.read a (i * caseBytes)
    let bad := differences c i b (i * resultBytes)
    match (c.machine i).step with
    | .error (.exit .stuck) => silent := silent + 1
    | .error _ => faults := faults + 1
    | .ok _ => pure ()
    unless bad.isEmpty do
      failed := failed + 1
      if failed ≤ 25 then
        IO.println s!"case {i}, {hex c.word.toNat}: {(reprStr (decode c.word)).replace "\n" " "}"
        for line in bad.take 6 do IO.println s!"  {line}"
  IO.println s!"{count} cases, {faults} fault, {silent} without a claim: {failed} differ"
  return if failed = 0 then 0 else 1

/-- How many words of a file of code the model covers. -/
def cover (path : String) : IO UInt32 := do
  let b ← IO.FS.readBinFile path
  let mut missing : Array Nat := #[]
  let mut wrong := 0
  for i in [0:b.size / 4] do
    let w := (List.range 4).foldl (fun w k => w + (b.get! (4 * i + k)).toNat * 256 ^ k) 0
    match decode (.ofNat 32 w) with
    | none => missing := missing.push w
    | some i => if encode i ≠ .ofNat 32 w then wrong := wrong + 1
  IO.println s!"{b.size / 4} words, {missing.size} not modelled, {wrong} encoded otherwise"
  for w in missing do IO.eprintln (hex w)
  return 0

/-! ## Cases for the AnTT version -/

def pack (w n : Nat) (f : Nat → BitVec w) : Nat :=
  (List.range n).foldr (fun i rest => (f i).toNat + 2 ^ w * rest) 0

/-- What `Stop-toNat` of `../antt/Arm64/Compare.antt` gives -/
def stopNumber : Stop → Nat
  | .exit .stuck => 1
  | .exit .spAlignment => 2
  | .exit (.alignment a) => 3 + 16 * a.toNat
  | .exit (.svc i) => 4 + 16 * i.toNat
  | .exit (.brk i) => 5 + 16 * i.toNat
  | .unmodelled w => 6 + 16 * w.toNat
  | .dataAbort a n => 7 + 16 * (a.toNat + 2 ^ 64 * n)
  | .fetchAbort => 8
  | .pcAlignment => 9

/-- Writes a module that checks `count` cases, and which of `count` times 40 words are modelled. -/
def antt (seed count : Nat) : IO Unit := do
  let mut g : Rng := ⟨.ofNat (seed * 1000003 + 12345)⟩
  IO.println "from Arm64.Compare use ends, goesTo, knows, start\nfrom Arm64.Machine use step
from X86.Init use refl, true, ◌≡◌"
  for i in [0:count] do
    let (c, g') := (Case.random (i + seed)).run g
    g := g'
    let args (pc : Nat) (x v : Nat) (flags : Nat) (mem : Nat) (word : String) :=
      s!"{hex pc}{word} {hex x} {hex v} {flags} {hex mem}"
    let bytes := pack 8 windowBytes fun k => (c.mem.get! k).toBitVec
    let s := c.machine i
    let at_ := args (pcOf i) (pack 64 32 fun r => s.regs.x[r]!) (pack 128 32 fun r => s.regs.v[r]!)
      s.regs.flags.toBits.toNat bytes s!" {hex c.word.toNat}"
    let test := match s.step with
      | .error e => s!"ends (step (start {at_})) {hex (stopNumber e)}"
      | .ok t => s!"goesTo (step (start {at_})) {args t.regs.pc.toNat
          (pack 64 32 fun r => t.regs.x[r]!) (pack 128 32 fun r => t.regs.v[r]!)
          t.regs.flags.toBits.toNat (pack 8 windowBytes fun k => t.mem.byte (.ofNat 64 (window + k))) ""}"
    IO.println s!"\ncase{i} : ({test}) ≡ true\nunfolding Arm64.Unfold.all\ncase{i} = refl"
    let mut words := 0
    let mut known := 0
    for k in [0:40] do
      let (r, g') := next64.run g
      g := g'
      let (_, mask, val) := classes[(i + k + seed) % classes.size]!
      let w : BitVec 32 := .ofNat 32 (val ||| (r &&& ~~~mask)).toNat
      words := words + w.toNat * 2 ^ (32 * k)
      if (decode w).isSome then known := known + 2 ^ k
    IO.println s!"\nwords{i} : knows 40 {hex words} {hex known} ≡ true\nunfolding Arm64.Unfold.all\nwords{i} = refl"

def main : List String → IO UInt32
  | ["gen", path, seed, count] => do
    gen path seed.toNat! count.toNat!
    return 0
  | ["check", cases, results] => check cases results
  | ["cover", path] => cover path
  | ["antt", seed, count] => do
    antt seed.toNat! count.toNat!
    return 0
  | _ => do
    IO.eprintln "usage: arm64-check gen CASES SEED COUNT | check CASES RESULTS | cover CODE | antt SEED COUNT"
    return 2
