#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs whole programs on this Mac: executables.py SEED COUNT.

Makes random programs that call functions and write to files, and builds an executable of each. It runs them on macOS,
and some on the Lean version of the model too, and compares what they write and how they end with what AnTT says that
they mean. Some run out of stack, and SIGTRAP must end them. It also compares some bytes of each file with what AnTT
says of them, and closes the pipe of a program that writes. It exits with 1 if anything differs."""
import os
import random
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

from functions import FUEL, SLOTS, Maker

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from build import executable, here, numbers  # noqa: E402

SIZE = 256  # bytes of data, of which the last ones start as zeros
STATICS = [0, 40, 128]
IMAGE, TOP = 0x1_0400_0000, 0x1_6F00_0000  # for the meaning. macOS chooses others.
model = here / "../../../arm64-model/lean/.lake/build/bin/arm64-run"


class Writer(Maker):
    """A function that writes, too. No word depends on where the program or its stack is, as macOS decides that."""
    first = 1

    def at(self, i):
        k = self.r.choice([k for k, start in enumerate(STATICS) if start <= i])
        return f"(Word.binary Binary.add (Word.address_of (Item.static_item {k})) (Word.number {i - STATICS[k]}))"

    def word(self, depth):
        if self.r.random() < 0.1:
            return self.r.choice(("Word.thread_pointer", f"(Word.load Bits8 {self.at(self.r.randrange(SIZE))})"))
        while True:  # `Maker` uses addresses as numbers now and then.
            word = super().word(depth)
            if word != self.slot(0) and not word.startswith("(Word.address_of"):
                return word

    def write(self):
        r = self.r
        file = r.choice((1, 1, 1, 2, 2, 7, 2**32 + 1, 2**64 - 1))
        size = r.choice((0, 1, 8, r.randrange(60)))
        length = f"(Word.number {size})"
        if r.random() < 0.3:  # a number that the program computes
            length, size = f"(Word.binary Binary.and {self.word(1)} (Word.number 31))", 31
        return f"(Statement.write (Word.number {file}) {self.data(max(size, 128))} {length} {self.target()})"

    def statement(self, depth, around, loops):
        if self.r.random() < 0.25:
            return self.write()
        return super().statement(depth, around, loops)


def program(r):
    counts = [0] + [r.randrange(1, 13) for _ in range(r.randrange(1, 4))]
    makers = [Writer(r, k, counts) for k in range(1, len(counts))]
    functions = [m.function() for m in makers]
    size = 16 + 8 * max(0, counts[1] - 8)
    size += size % 16
    given = [r.randrange(4)] + [r.getrandbits(r.choice((4, 64))) for _ in range(counts[1] - 1)]
    if r.random() < 0.4:  # a frame so large that a few calls fill the stack, or one that just fits or just doesn't
        k = r.randrange(len(functions))
        old = f"size = {makers[k].size};"
        assert old in functions[k]
        big = r.choice((16000, 32000, 60000))
        if r.random() < 0.5:
            k, big, given[0] = 0, 65536 - (size + 16) - 16 + 16 * r.randrange(2), 0  # It then calls no other.
            old = f"size = {makers[k].size};"
        functions[k] = functions[k].replace(old, f"size = {big};")
    call = f"(Statement.call 1 [ {', '.join(f'(Word.number {n})' for n in given)} ] (Word.below 8))"
    body = f"Statement.then {call} (Statement.return (Word.load Bits64 (Word.below 8)))"
    functions.insert(0, f"record {{ parameters = 0; size = {size}; body = {body} }}")
    initial = [r.randrange(256) for _ in range(r.choice((0, 1, 100, SIZE - 8, SIZE)))]
    return functions, initial, [f for f in (1, 2) if r.random() < 0.9]


HEADER = f"""from Arm64.MacOS.MachO use File
from Arm64.MacOS.Process use Event
from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌^◌
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from RattleArm64.Evaluate use Outcome, evaluate, simple_host
from RattleArm64.Floats use Arithmetic, Comparison, Operation
from RattleArm64.Functions use Function, Statement, spilled_count
from RattleIeee.Arithmetic use
    ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
from RattleArm64.Meaning use Bytes, World, entered
from RattleArm64.Program use Program, data_start, file, pieces
from RattleArm64.Theorem.Programs use world_of
use RattleMini.Item
from RattleMini.Item use Item
use RattleMini.Words
from RattleMini.Words use Binary, Command, Unary, Word
from X86.Init use BitVec, List, ◌#◌
use X86.Std.BitVec
from X86.Std.BitVec use toNat
use X86.Std.List
from X86.Std.List use length
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, cond, false, true, ◌&&◌
from std.List use [], map, ◌++◌, ◌∷◌

-- Memory at the start. What is outside of the data must not matter.
first_bytes : Program → Bytes
first_bytes program a =
    let start = {IMAGE} + data_start in
    cond (leb start a && ltb a (start + program.size))
      (toNat (List.getD program.initial (a - start) (0 # 8))) ((a * 7 + 3) % 256)

written : List Event → List ℕ
written [] = []
written (e ∷ rest) = (toNat e.fd ∷ (length e.bytes ∷ map toNat e.bytes)) ++ written rest

-- How it ends, and then what it has written: with 0 and its result, 1 if there is no stack left, or 2 if
-- something is wrong
seen : Outcome → List ℕ
seen (Outcome.returning result out _) = 0 ∷ (result % 256 ∷ written out)
seen (Outcome.overflowed out) = 1 ∷ (0 ∷ written out)
seen _ = [ 2, 0 ]

meaning : Program → (is_open : ℕ → Bool) → List ℕ
meaning program is_open = elim program.functions [
  | [] ↦ [ 2, 0 ]
  | f ∷ _ ↦
      let world = world_of program {IMAGE} {TOP} in
      cond (leb (world.limit + f.size + 16) {TOP})
        (seen
          (evaluate world (simple_host is_open) 12345 {FUEL} (record {{ pointer = {TOP} - 16; size = f.size }})
            f.body [] (entered ({TOP} - 16) 0 12345 (spilled_count f.parameters) (λ _. 0) (first_bytes program))))
        [ 1, 0 ]
]

-- Of the file, with a signature that a proof could not tell from another
bytes_at : Program → List ℕ → List ℕ
bytes_at program places =
    let made = file program (λ i. (i * 5 + 1) # 8) in made.size ∷ map (λ i. toNat (made.byte i)) places
"""


def listed(items):
    return f"[ {', '.join(map(str, items))} ]" if items else "[]"


def events(values):
    """What went to each file, and how often, from `written`."""
    out, writes = {1: b"", 2: b""}, 0
    while values:
        file, size = values[:2]
        if file in out:
            out[file] += bytes(values[2:2 + size])
        assert file in out or not size
        values = values[2 + size:]
        writes += 1
    return out, writes


def run(command, is_open):
    """How it ends, and what it writes to standard output and standard error."""
    def close():
        for file in (1, 2):
            if file not in is_open:
                os.close(file)
    got = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, preexec_fn=close, timeout=60)
    return got.returncode, got.stdout, got.stderr


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    programs = [program(r) for _ in range(count)]
    text, names, places = HEADER, [], []
    for i, (functions, initial, is_open) in enumerate(programs):
        # The headers, and some bytes of the code and of what follows
        places.append([r.randrange(500) for _ in range(8)] + [4096 + r.randrange(2000) for _ in range(8)]
                      + [r.randrange(4096, 32768) for _ in range(8)] + [16384 + r.randrange(SIZE) for _ in range(8)])
        test = "".join(f"cond (eqb (n % 2 ^ 32) {f}) true (" for f in is_open) + "false" + ")" * len(is_open)
        text += (f"\nprogram{i} : Program\nprogram{i} = record {{\n  functions = {listed(functions)};\n"
                 f"  initial = {listed([f'{b} # 8' for b in initial])};\n  size = {SIZE};\n"
                 f"  statics = {listed(STATICS)};\n}}\n"
                 f"\npieces{i} : List ℕ\npieces{i} = pieces program{i}\n"
                 f"\nmeaning{i} : List ℕ\nmeaning{i} = meaning program{i} λ n. {test}\n"
                 f"\nbytes{i} : List ℕ\nbytes{i} = bytes_at program{i} {listed(places[-1])}\n")
        names += [f"pieces{i}", f"meaning{i}", f"bytes{i}"]
    out = numbers(text, names)
    problems, returned, trapped, writes, on_model, words = [], 0, 0, 0, 0, 0
    with tempfile.TemporaryDirectory() as folder:
        for i, (functions, _, is_open) in enumerate(programs):
            pieces, (kind, result, *rest), (size, *some) = out[3 * i:3 * i + 3]
            made = executable(pieces)
            if made is None or kind == 2:
                problems.append((i, "It has no code or no meaning."))
                continue
            path = Path(folder) / f"program{i}"
            path.write_bytes(made)
            path.chmod(0o755)
            start = pieces[2]
            ours = [made[p] if p < start else ((p - start) * 5 + 1) % 256 for p in places[i]]
            if size != len(made) or ours != some:
                problems.append((i, "The file has other bytes."))
            wrote, n = events(rest)
            meant = (-signal.SIGTRAP if kind else result, wrote[1], wrote[2])
            got = run([path], is_open)
            if got != meant:
                problems.append((i, f"macOS: {got}, meaning: {meant}"))
            if is_open == [1, 2] and model.exists() and on_model < 20:
                on_model += 1
                got = run([model, path], is_open)
                if got != ((133, *meant[1:]) if kind else meant):
                    problems.append((i, f"model: {got}, meaning: {meant}"))
            returned, trapped, writes, words = returned + (not kind), trapped + kind, writes + n, words + pieces[5]
    # Nobody reads what this one writes. It would exit with 1 if it went on.
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "hello"
        subprocess.run([here / "build.py", "Example.Hello", "hello", path], check=True)
        if run([path], [1, 2]) != (0, b"Hello from compiled code!\n", b""):
            problems.append(("hello", "It doesn't print its text."))
        read, write = os.pipe()
        os.close(read)
        got = subprocess.run([path], stdout=write).returncode
        os.close(write)
        if got != -signal.SIGPIPE:
            problems.append(("hello", f"With nobody to read, it ends with {got}."))
    print(f"{count} executables, {words} instructions, {returned} exit, {trapped} run out of stack, {writes} writes, "
          f"{on_model} on the model too, {len(problems)} differ")
    for i, what in problems[:3]:
        print(i, what, programs[i] if isinstance(i, int) else "")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
