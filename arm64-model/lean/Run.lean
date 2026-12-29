-- SPDX-License-Identifier: Apache-2.0
import Arm64.MacOS.Launch

/-! `arm64-run FILE` runs a Mach-O executable on the model: every step is one of `Process.step`. Its
writes to standard output and standard error are real, and other descriptors are closed.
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

/-- Runs to the end. Returns the exit status, or says where the model has no step. -/
partial def go (flat : Memory → Memory) (p : Process) (steps : Nat) (count : Bool) : IO UInt32 := do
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
    match p.step { sent := size } with
    | some ([], q) => go flat q (steps + 1) count
    | some (out :: _, q) =>
      if let some stream ← outputs out.fd then
        stream.write ⟨(out.bytes.map fun b => b.toNat.toUInt8).toArray⟩
        stream.flush
        go flat q (steps + 1) count
      else match p.step { reply := .fails 9#64 } with  -- EBADF
        | some (_, q) => go flat q (steps + 1) count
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

/-- As `choice` there: X18, X1, the errno, the bytes sent, the kind of reply, and the flags. -/
def choice (l : List Nat) : Choice where
  x18 := .ofNat 64 (l.getD 0 0)
  x1 := .ofNat 64 (l.getD 1 0)
  sent := l.getD 3 0
  reply := match l.getD 4 0 with
    | 0 => .done
    | 1 => .fails (.ofNat 64 (l.getD 2 0))
    | _ => .kills
  flags := .ofBits (.ofNat 4 (l.getD 5 0))

def statusNumber : Status → Nat
  | .running => 0
  | .killed => 1
  | .exited b => 2 + b.toNat
  | .trapped => 258

/-- Up to `fuel` steps. Returns the choices, the last also if it was not possible, the bytes written,
and the end. Most choices for a system call are possible. -/
def travel : (fuel seed : Nat) → Process → List (List Nat) × List (List Nat) × Process
  | 0, _, p => ([], [], p)
  | fuel + 1, seed, p =>
    let r := randoms (seed * 131 + fuel) 7
    let size := p.machine.regs.x[2].toNat % 2 ^ 31
    let c := [r[0]!, r[1]!, if r[6]! % 16 = 0 then r[2]! else 1 + r[2]! % 200,
      if r[3]! % 4 = 0 then size else r[3]! % (size + 1 + r[6]! % 2),
      if r[4]! % 8 < 6 then 0 else r[4]! % 8 - 5, r[5]! % 16]
    match p.step (choice c) with
    | none => ([c], [], p)
    | some (es, q) =>
      let (cs, out, last) := travel fuel seed q
      (c :: cs, es.map (fun e => e.fd.toNat :: e.bytes.length :: e.bytes.map (·.toNat)) ++ out, last)

def antt (seed : Nat) (path : String) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let file : File := ⟨data.size, fun i => (data.get! i).toBitVec⟩
  IO.println "from Arm64.MacOS.Compare use Option-image, patched, travels\nfrom Arm64.MacOS.MachO use File, File-ofNat, parse
from X86.Init use List, [], ◌∷◌, true, refl, ◌≡◌\nuse X86.Std.List\n\nunfoldable file : File"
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
  let p := launch file image
  for i in [0:12] do
    let (choices, out, last) := travel 90 (seed * 100 + i) p
    let end_ := pack 64 (statusNumber last.status :: last.machine.regs.pc.toNat ::
      last.machine.regs.flags.toBits.toNat :: (List.range 32).map fun r => last.machine.regs.x[r]!.toNat)
    IO.println s!"\nrun{i} : travels file {choices.length} {hex (pack 64 choices.flatten)} {
      hex (pack 64 out.flatten)} {hex end_} ≡ true\nunfolding Arm64.Unfold.all Arm64.MacOS.Compare.all file\nrun{i} = refl"

def main (args : List String) : IO UInt32 := do
  if let ["--antt", seed, path] := args then
    antt seed.toNat! path
    return 0
  let (count, args) := match args with
    | "--steps" :: rest => (true, rest)
    | _ => (false, args)
  let [path] := args | do
    IO.eprintln "usage: arm64-run [--steps] FILE | arm64-run --antt SEED FILE"
    return 64
  let data ← IO.FS.readBinFile path
  let file : File := ⟨data.size, fun i => (data.get! i).toBitVec⟩
  match parse file with
  | none =>
    IO.eprintln s!"{path} is not a Mach-O executable that the model covers."
    return 65
  | some image =>
    let p := launch file image
    let ranges := (stackTop - stackBytes, stackBytes) ::
      (image.segments.filter (·.perm.write)).map fun s => (s.start, s.size)
    go (flatten ranges p.machine.mem) p 0 count
