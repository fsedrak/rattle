-- SPDX-License-Identifier: Apache-2.0
import Arm64.MacOS.Launch

/-! `arm64-run FILE` runs a Mach-O executable on the model: every step is one of `Process.step`. Its
writes to standard output and standard error are real, and other descriptors are closed. -/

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

def main (args : List String) : IO UInt32 := do
  let (count, args) := match args with
    | "--steps" :: rest => (true, rest)
    | _ => (false, args)
  let [path] := args | do
    IO.eprintln "usage: arm64-run [--steps] FILE"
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
