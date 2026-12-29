-- SPDX-License-Identifier: Apache-2.0
import Arm64.MacOS.Launch

/-! `arm64-run FILE ARGUMENTS` runs a Mach-O executable on the model: every step is one of
`Process.step`. Its writes to standard output and standard error are real, and other descriptors are
closed. `../test/kernel.c` starts it with `--ask FROM TO`: then the answers to all system calls come
from macOS, by these two files.
`arm64-run --antt SEED FILE` writes cases for the AnTT version of the model instead. -/

open Arm64 MacOS

def outputs (fd : BitVec 32) : IO (Option IO.FS.Stream) := do
  if fd = 1#32 then return some (← IO.getStdout)
  if fd = 2#32 then return some (← IO.getStderr)
  return none

/-- The same memory, faster to read after many stores, each of which adds a layer to `byte`. `ranges`
are all that the program may write. `first` is the memory at the start, right for all else. -/
def flatten (ranges : List (Nat × Nat)) (first m : Memory) : Memory :=
  let copies := ranges.map fun (start, size) =>
    (start, size, Array.ofFn (n := size / 64) fun i => Thunk.mk fun _ =>
      Array.ofFn (n := 64) fun j => m.byte (.ofNat 64 (start + 64 * i + j)))
  { perm := first.perm
    byte := fun a =>
      let a' := a.toNat
      match copies.find? fun (start, size, _) => start ≤ a' && a' < start + size with
      | some (start, _, blocks) =>
        (blocks[(a' - start) / 64]?.bind fun b => b.get[(a' - start) % 64]?).getD 0#8
      | none => first.byte a }

/-! ## Answers from macOS -/

structure Kernel where
  fromIt : IO.FS.Handle
  toIt : IO.FS.Handle

def wordBytes (n : Nat) : ByteArray := ⟨(Array.range 8).map fun k => .ofNat (n / 256 ^ k)⟩

partial def Kernel.take (k : Kernel) (size : Nat) (before : ByteArray := .empty) : IO ByteArray := do
  if before.size = size then return before
  let more ← k.fromIt.read (.ofNat (size - before.size))
  if more.isEmpty then throw (.userError "nobody answers")
  k.take size (before ++ more)

def Kernel.word (k : Kernel) : IO Nat := do
  return (← k.take 8).toList.foldr (fun b n => b.toNat + 256 * n) 0

/-- What macOS answers to a call: whether it fails, X0, and what it has put into memory. `kernel.c`
gets the call's number, eight registers, the index of each address that it reads with what is there,
and that of the address where it puts something. -/
def Kernel.ask (k : Kernel) (s : Machine) (call : Call) : IO (Bool × Nat × List (BitVec 8)) := do
  let size (it : Nat × Extent) := it.2.size s.mem (argument s) (argument s it.1)
  let mut out := wordBytes call.number
  for i in [0:8] do out := out ++ wordBytes (argument s i).toNat
  out := out ++ wordBytes call.reads.length
  for (it, bytes) in call.reads.zip (taken s call) do
    out := out ++ wordBytes it.1 ++ wordBytes bytes.length ++ ⟨(bytes.map fun b => b.toNat.toUInt8).toArray⟩
  match call.fills with
  | none => out := out ++ wordBytes 0 ++ wordBytes 0
  | some it => out := out ++ wordBytes it.1 ++ wordBytes (size it)
  k.toIt.write out
  k.toIt.flush
  let failed ← k.word
  let x0 ← k.word
  let got ← k.take (← k.word)
  return (failed != 0, x0, got.toList.map (·.toBitVec))

/-- A choice for this step, with what macOS says if the process asks for something -/
def Kernel.choose (k : Kernel) (s : Machine) : IO Choice := do
  let .error (.exit (.svc _)) := s.step | return {}
  let number := s.regs.x[16].toNat
  let call? := if number = 4 then some ⟨4, 3, [(1, .argument 2)], none⟩ else callOf number
  let some call := call? | return {}
  let (failed, x0, got) ← k.ask s call
  if failed then return { got, reply := .fails (.ofNat 64 x0) }
  return { got, answer := .ofNat 64 x0, sent := x0 }

/-- Runs to the end. Returns the exit status, or says where the model has no step. -/
partial def go (kernel : Option Kernel) (flat : Memory → Memory) (p : Process) (steps : Nat)
    (count : Bool) : IO UInt32 := do
  let p := if steps % 200 = 199 then { p with machine.mem := flat p.machine.mem } else p
  -- A write is first tried with all its bytes, to learn what they are.
  let size := p.machine.regs.x[2].toNat
  match p.status with
  | .exited status =>
    if count then IO.eprintln s!"{steps} steps"
    return .ofNat status.toNat
  | .killed => return 141
  | .trapped => return 133
  | .running =>
    let choice ← match kernel with
      | some kernel => kernel.choose p.machine
      | none => pure { sent := size }
    match p.step choice with
    | some ([], q) => go kernel flat q (steps + 1) count
    | some (out :: _, q) =>
      let stream ← match out with
        | .wrote fd _ => outputs fd
        | .asked .. => pure none
      if let some stream := stream then
        if kernel.isNone then
          stream.write ⟨(out.bytes.map fun b => b.toNat.toUInt8).toArray⟩
          stream.flush
      if kernel.isSome || stream.isSome then go kernel flat q (steps + 1) count
      else match p.step { reply := .fails 9#64 } with  -- EBADF
      | some (_, q) => go kernel flat q (steps + 1) count
      | none => return 70
    | none =>
      let why := match p.machine.step with
        | .error e => reprStr e
        | .ok _ => "a step that is not possible"
      IO.eprintln s!"The model stops at PC {p.machine.regs.pc} after {steps} steps: {why}"
      return 70

/-! ## Cases for the AnTT version. `../antt/Arm64/MacOS/Compare.antt` has the other half. -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def list (l : List Nat) : String := s!"[ {", ".intercalate (l.map hex)} ]"

/-- Digits of `w` bits, the first the lowest -/
def pack (w : Nat) (l : List Nat) : Nat := l.foldr (fun d rest => d + 2 ^ w * rest) 0

/-- `n` numbers of 64 bits, by the SplitMix64 generator -/
def randoms (seed n : Nat) : List Nat := (List.range n).map fun i =>
  let z : UInt64 := .ofNat (seed * 1000003 + i + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31)).toNat

/-- As `Option-image` there: 0 if the file is refused. -/
def imageNumber : Option Image → Nat
  | none => 0
  | some i => 1 + 2 * pack 64 (i.entry :: i.segments.length :: i.segments.flatMap fun s =>
      [s.start, s.size, s.fileStart, s.fileSize,
        s.perm.read.toNat + 2 * s.perm.write.toNat + 4 * s.perm.exec.toNat])

/-- As `made-up` there -/
def madeUp (size seed : Nat) : List (BitVec 8) :=
  (List.range size).map fun i => .ofNat 8 (seed / 256 ^ (i % 8) + 31 * i)

/-- As `choice` there: X18, X1, the errno, the bytes sent, the kind of reply, the flags, how many bytes
come and what they are made of, and the answer. -/
def choice (l : List Nat) : Choice where
  x18 := .ofNat 64 (l.getD 0 0)
  x1 := .ofNat 64 (l.getD 1 0)
  sent := l.getD 3 0
  reply := match l.getD 4 0 with
    | 0 => .done
    | 1 => .fails (.ofNat 64 (l.getD 2 0))
    | _ => .kills
  flags := .ofBits (.ofNat 4 (l.getD 5 0))
  got := madeUp (l.getD 6 0) (l.getD 7 0)
  answer := .ofNat 64 (l.getD 8 0)

def statusNumber : Status → Nat
  | .running => 0
  | .killed => 1
  | .exited b => 2 + b.toNat
  | .trapped => 258

def eventNumbers : Event → List Nat
  | .wrote fd bytes => 0 :: fd.toNat :: bytes.length :: bytes.map (·.toNat)
  | .asked number arguments taken got answer failed =>
    1 :: number :: arguments.length :: arguments.map (·.toNat) ++
      taken.length :: taken.flatMap (fun l => l.length :: l.map (·.toNat)) ++
      got.length :: got.map (·.toNat) ++ [answer.toNat, failed.toNat]

/-- How many bytes a call may put into memory, at most a few thousand -/
def mostBytes (s : Machine) : Nat :=
  match (callOf s.regs.x[16].toNat).bind (·.fills) with
  | some it => min 3000 (it.2.size s.mem (argument s) (argument s it.1))
  | none => 0

/-- Up to `fuel` steps. Returns the choices, the last also if it was not possible, the bytes written,
and the end. Most choices for a system call are possible. -/
def travel : (fuel seed : Nat) → Process → List (List Nat) × List (List Nat) × Process
  | 0, _, p => ([], [], p)
  | fuel + 1, seed, p =>
    let r := randoms (seed * 131 + fuel) 10
    let most := mostBytes p.machine
    let whole := if most = statBytes then 15 else 5
    let got := if r[7]! % 16 < whole then most else r[7]! % (most + 1 + r[7]! % 9 / 8)
    let size := p.machine.regs.x[2].toNat % 2 ^ 31
    let c := [r[0]!, r[1]!, if r[6]! % 16 = 0 then r[2]! else 1 + r[2]! % 200,
      if r[3]! % 4 = 0 then size else r[3]! % (size + 1 + r[6]! % 2),
      if r[4]! % 16 < 11 then 0 else if r[4]! % 16 < 15 then 1 else 2, r[5]! % 16, got, r[8]!,
      if r[9]! % 16 < 15 then got else r[9]!]
    match p.step (choice c) with
    | none => ([c], [], p)
    | some (es, q) =>
      let (cs, out, last) := travel fuel seed q
      (c :: cs, es.map eventNumbers ++ out, last)

def text (s : String) : List (BitVec 8) := s.toUTF8.toList.map (·.toBitVec)

def antt (seed : Nat) (path : String) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let file : File := ⟨data.size, fun i => (data.get! i).toBitVec⟩
  IO.println "from Arm64.MacOS.Compare use Option-image, patched, travels\nfrom Arm64.MacOS.MachO use File, File-ofNat, parse
from X86.Init use List, [], ◌∷◌, true, refl, ◌≡◌, ◌#◌\nuse X86.Std.List\n\nunfoldable file : File"
  IO.println s!"file = File-ofNat {data.size} {hex (pack 8 (data.toList.map (·.toNat)))}"
  -- For each byte of the headers: the file as it is, with each bit of the byte changed, and with
  -- another byte
  let headers := 32 + (List.range 4).foldl (fun n i => n + data[20 + i]!.toNat * 256 ^ i) 0
  for i in [0:headers] do
    let old := data[i]!.toNat
    let bytes := old :: (randoms (seed * 100000 + i) 1).map (· % 256) ++
      (List.range 8).map fun k => old ^^^ 2 ^ k
    let images := bytes.map fun byte =>
      imageNumber (parse ⟨file.size, fun j => if j = i then .ofNat 8 byte else file.byte j⟩)
    IO.println s!"\nparse{i} : List.map (λ b. Option-image (parse (patched file {i} b))) {list bytes} ≡ {
      list images}
unfolding Arm64.Unfold.all Arm64.MacOS.Compare.all file\nparse{i} = refl"
  let some image := parse file | return
  let arguments := ["calls", "", "a file"].map text
  let variables := ["A=1"].map text
  let texts (l : List (List (BitVec 8))) :=
    "[ " ++ ", ".intercalate (l.map fun s => if s.isEmpty then "[]" else
      "[ " ++ ", ".intercalate (s.map fun b => s!"{b.toNat} # 8") ++ " ]") ++ " ]"
  let p := launch file image arguments variables
  for i in [0:12] do
    let (choices, out, last) := travel 90 (seed * 100 + i) p
    let end_ := pack 64 (statusNumber last.status :: last.machine.regs.pc.toNat ::
      last.machine.regs.flags.toBits.toNat :: (List.range 32).map fun r => last.machine.regs.x[r]!.toNat)
    IO.println s!"\nrun{i} : travels file {texts arguments} {texts variables} {choices.length} {hex (pack 64 choices.flatten)} {
      hex (pack 64 out.flatten)} {hex end_} ≡ true\nunfolding Arm64.Unfold.all Arm64.MacOS.Compare.all file\nrun{i} = refl"

def main (args : List String) : IO UInt32 := do
  if let ["--antt", seed, path] := args then
    antt seed.toNat! path
    return 0
  let (kernel, args) ← match args with
    | "--ask" :: fromIt :: toIt :: rest => do
      let kernel : Kernel := ⟨← IO.FS.Handle.mk fromIt .read, ← IO.FS.Handle.mk toIt .write⟩
      pure (some kernel, rest)
    | _ => pure (none, args)
  let (count, args) := match args with
    | "--steps" :: rest => (true, rest)
    | _ => (false, args)
  let (variables, args) := match args with
    | "--variables" :: n :: rest => (rest.take n.toNat!, rest.drop n.toNat!)
    | _ => ([], args)
  let path :: _ := args | do
    IO.eprintln "usage: arm64-run [--ask FROM TO] [--steps] [--variables COUNT VARIABLES] FILE ARGUMENTS
       arm64-run --antt SEED FILE"
    return 64
  let data ← IO.FS.readBinFile path
  let file : File := ⟨data.size, fun i => (data.get! i).toBitVec⟩
  match parse file with
  | none =>
    IO.eprintln s!"{path} is not a Mach-O executable that the model covers."
    return 65
  | some image =>
    let p := launch file image (args.map text) (variables.map text)
    let ranges := (stackTop - stackBytes, stackBytes) ::
      (image.segments.filter (·.perm.write)).map fun s => (s.start, s.size)
    go kernel (flatten ranges p.machine.mem) p 0 count
