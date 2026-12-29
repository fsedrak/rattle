#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs whole programs on this Mac: executables.py SEED COUNT.

Makes random programs that call functions, use files and what they are started with, and may exit anywhere, and builds
an executable of each. It runs them on macOS, and some on the Lean version of the model too, where macOS answers their
calls, and compares what they write and how they end with what AnTT says that they mean. For that `asks` below says what
macOS answers. Some run out of stack, and SIGTRAP must end them. It also compares some bytes of each file with what AnTT
says of them, and closes the pipe of a program that writes. It exits with 1 if anything differs."""
import os
import random
import signal
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

from functions import FUEL, SLOTS, Maker

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from build import executable, here, numbers  # noqa: E402

SIZE = 256  # bytes of data, of which the last ones start as zeros
PATHS = {"in": SIZE, "no": SIZE + 8}  # after the rest of the data. The program runs where there is a file `in`.
STATICS = [0, 40, 128, *PATHS.values()]
HERE = 2**64 - 2
ASKED = 2**40  # above every file's number
IMAGE, TOP = 0x1_0400_0000, 0x1_6F00_0000  # for the meaning. macOS chooses others.
model = here / "../../../arm64-model/lean/.lake/build/bin/arm64-run"


class Writer(Maker):
    """A function that writes, too. No word depends on where the program or its stack is, as macOS decides that."""
    first = 1

    def at(self, i):
        k = self.r.choice([k for k, start in enumerate(STATICS[:3]) if start <= i])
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

    def ask(self):
        """Another system call, one whose answer `asks` knows"""
        r = self.r
        file = r.choice((0, 0, 0, 0, 3, 3, 4, 7, 2**32))
        path = [f"(Word.address_of (Item.static_item {3 + i}))" for i in range(2)]
        n = r.choice((0, 1, 8, r.randrange(120)))
        kind = r.randrange(16)
        if kind < 5:
            number, given = 3, [file, self.data(128), n]
        elif kind < 8:
            number, given = 153, [file, self.data(128), n, r.randrange(400)]
        elif kind < 10:
            number, given = 199, [file, r.randrange(-50, 400) % 2**64, r.choice((0, 0, 1, 1, 2, 9))]
        elif kind < 13:
            number, given = 463, [HERE, path[r.random() < 0.2], 0, 0]
        else:
            number, given = r.choice((
                (6, [file]), (154, [file, self.data(128), n, 3]), (339, [r.choice((7, 2**32 - 1)), self.data(144)]),
                (470, [HERE, path[1], self.data(144), 0]), (472, [HERE, path[1], 0]), (488, [HERE, path[1], HERE, path[0], 0])))
        words = [w if isinstance(w, str) else f"(Word.number {w})" for w in given]
        return f"(Statement.ask {number} [ {', '.join(words)} ] {self.target()})"

    def statement(self, depth, around, loops):
        kind = self.r.random()
        if kind < 0.02:
            return f"(Statement.quit {self.word(2)})"
        if kind < 0.2:
            return self.ask()
        if kind < 0.35:
            return self.write()
        return super().statement(depth, around, loops)


def program(r):
    counts = [0] + [r.randrange(1, 13) for _ in range(r.randrange(1, 4))]
    makers = [Writer(r, k, counts) for k in range(1, len(counts))]
    functions = [m.function() for m in makers]
    size = 16 + 8 * max(0, counts[1] - 8)
    size += 24 + (size + 24) % 16
    most = r.choice((128, 256))
    arguments = [bytes(r.randrange(1, most) for _ in range(r.choice((0, 1, 9)))) for _ in range(r.randrange(4))]
    variables = [b"%c=%d" % (65 + i, r.randrange(1000)) for i in range(r.randrange(3))]
    parameters = r.randrange(4)
    given = [r.randrange(4)] + [r.getrandbits(r.choice((4, 64))) for _ in range(counts[1] - 1)]
    given[1:] = [started_with(r, parameters, arguments, variables) or n for n in given[1:]]
    if r.random() < 0.4:  # a frame so large that a few calls fill the stack, or one that just fits or just doesn't
        k = r.randrange(len(functions))
        old = f"size = {makers[k].size};"
        assert old in functions[k]
        big = r.choice((16000, 32000, 60000))
        if r.random() < 0.5:
            k, big, given[0] = 0, 65536 - (size + 16) - 16 + 16 * r.randrange(2), 0  # It then calls no other.
            old = f"size = {makers[k].size};"
        functions[k] = functions[k].replace(old, f"size = {big};")
    call = f"(Statement.call 1 [ {', '.join(n if isinstance(n, str) else f'(Word.number {n})' for n in given)} ] (Word.below 32))"
    body = f"Statement.then {call} (Statement.return (Word.load Bits64 (Word.below 32)))"
    functions.insert(0, f"record {{ parameters = {parameters}; size = {size}; body = {body} }}")
    initial = [r.randrange(256) for _ in range(r.choice((0, 1, 100, SIZE, SIZE, SIZE, SIZE)))]
    if len(initial) == SIZE:  # Else both paths are empty.
        initial += b"".join(path.encode().ljust(8, b"\0") for path in PATHS)
    contents = bytes(r.randrange(256) for _ in range(r.randrange(300)))
    return functions, initial, [f for f in (1, 2) if r.random() < 0.9], arguments, variables, contents


def started_with(r, parameters, arguments, variables):
    """A word of `main` that depends on what the program is started with, but not on where that is"""
    load = lambda width, a, n: f"(Word.load {width} (Word.binary Binary.add {a} (Word.number {n})))"
    parameter = lambda i: f"(Word.load Bits64 (Word.below {8 * (i + 1)}))"
    kind = r.randrange(5)
    if kind == 0 and parameters:
        return f"(Word.binary Binary.and {parameter(0)} (Word.number {2**32 - 1}))"
    for which, all_of, first in (1, arguments, 1), (2, variables, 0):
        if kind == which and parameters > which:
            if all_of and r.random() < 0.8:  # a letter, or the zero at the end
                i = r.randrange(len(all_of))
                return load("Bits8", load("Bits64", parameter(which), 8 * (first + i)), r.randrange(len(all_of[i]) + 1))
            return load("Bits64", parameter(which), 8 * (first + len(all_of)))
    return None


def input_bytes(arguments, variables):
    """What is at the stack's top, as in arm64-model/lean/Arm64/MacOS/Launch.lean"""
    tables, texts, start = b"", b"", TOP + 8 * (len(arguments) + len(variables) + 2)
    for all_of in arguments, variables:
        for text in all_of:
            tables += (start + len(texts)).to_bytes(8, "little")
            texts += text + b"\0"
        tables += bytes(8)
    return tables + texts, TOP + 8 * (len(arguments) + 1)


HEADER = f"""from Arm64.MacOS.Calls use Call
from Arm64.MacOS.MachO use File
from Arm64.MacOS.Process use Event
from Prim.Native.Nat use suc, zero, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌^◌
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from RattleArm64.Evaluate use Outcome, Reply, evaluate, simple_host
from RattleArm64.Floats use Arithmetic, Comparison, Operation
from RattleArm64.Functions use Function, Statement, spilled_count
from RattleIeee.Arithmetic use
    ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
from RattleArm64.Atomics use Atomic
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
from X86.Std.List use get?, length
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, cond, false, true, ◌&&◌, ◌||◌
from std.Option use Option, none, some
from std.List use [], map, ◌++◌, ◌∷◌

-- Memory at the start. What is outside of the data must not matter.
first_bytes : Program → (inputs : List ℕ) → Bytes
first_bytes program inputs a =
    let start = {IMAGE} + data_start in
    cond (leb start a && ltb a (start + program.size))
      (toNat (List.getD program.initial (a - start) (0 # 8)))
      (cond (leb {TOP} a && ltb a ({TOP} + length inputs)) (List.getD inputs (a - {TOP}) 0) ((a * 7 + 3) % 256))

written : List Event → List ℕ
written [] = []
written (Event.wrote fd bytes ∷ rest) = (toNat fd ∷ (length bytes ∷ map toNat bytes)) ++ written rest
-- Of another call, only which it was and whether it failed
written (Event.asked number _ _ _ _ failed ∷ rest) =
    (({ASKED} + 2 * number + cond failed 1 0) ∷ [ 0 ]) ++ written rest

-- What macOS answers. These are the open files, and where the next read of each starts.
abbrev Files : Type 0
Files = List (ℕ × ℕ)

position : Files → ℕ → Option ℕ
position [] n = none
position ((file, at) ∷ rest) n = cond (eqb file n) (some at) (position rest n)

without : Files → ℕ → Files
without [] n = []
without ((file, at) ∷ rest) n = cond (eqb file n) (without rest n) ((file, at) ∷ without rest n)

files_after : Files → List Event → Files
files_after files [] = files
files_after files (Event.wrote _ _ ∷ rest) = files_after files rest
files_after files (Event.asked number given _ got x0 true ∷ rest) = files_after files rest
files_after files (Event.asked number given _ got x0 false ∷ rest) =
    let file = toNat (List.getD given 0 (0 # 64)) % 2 ^ 32 in
    let old : ℕ = elim (position files file) [ some at ↦ at | none ↦ 0 ] in
    files_after
      (cond (eqb number 3) ((file, old + length got) ∷ without files file)
        (cond (eqb number 6) (without files file)
          (cond (eqb number 199) ((file, toNat x0) ∷ without files file)
            (cond (eqb number 463) ((toNat x0, 0) ∷ files) files))))
      rest

lowest_free : (is_open : ℕ → Bool) → Files → (tries n : ℕ) → ℕ
lowest_free is_open files zero n = n
lowest_free is_open files (suc tries) n =
    cond (is_open n) (lowest_free is_open files tries (n + 1))
      (elim (position files n) [ some _ ↦ lowest_free is_open files tries (n + 1) | none ↦ n ])

fails : ℕ → Reply
fails error = record {{ got = []; x0 = error; failed = true }}

says : ℕ → Reply
says n = record {{ got = []; x0 = n; failed = false }}

gets : List (BitVec 8) → Reply
gets got = record {{ got = got; x0 = length got; failed = false }}

-- Below 0, for a number of 64 bits, or else that number
sought : ℕ → ℕ → Reply
sought start offset =
    let sum = (start + offset) % 2 ^ 64 in cond (ltb sum (2 ^ 63)) (says sum) (fails 22)

asks : (is_open : ℕ → Bool) (contents : List (BitVec 8)) → List Event → Call → (ℕ → ℕ) → Bytes → Reply
asks is_open contents out kind given bytes =
    let files = files_after [ (0, 0) ] out in
    let part = λ (start : ℕ). gets (List.take (given 2) (List.drop start contents)) in
    let number = kind.number in
    cond (eqb number 463)
      (cond (eqb (bytes (given 1)) 105) (says (lowest_free is_open files 500 0)) (fails 2))
      (cond (eqb number 470 || (eqb number 472 || eqb number 488)) (fails 2)
        (cond (eqb number 154 || eqb number 339) (fails 9)
          (elim (position files (given 0 % 2 ^ 32)) [
            | none ↦ fails 9
            | some at ↦
                cond (eqb number 3) (part at)
                  (cond (eqb number 153) (part (given 3))
                    (cond (eqb number 6) (says 0)
                      (cond (eqb (given 2) 0) (sought 0 (given 1))
                        (cond (eqb (given 2) 1) (sought at (given 1))
                          (cond (eqb (given 2) 2) (sought (length contents) (given 1)) (fails 22))))))
          ])))

-- How it ends, and then what it has written: with 0 and its result, 1 if there is no stack left, or 2 if
-- something is wrong
seen : Outcome → List ℕ
seen (Outcome.returning result out _) = 0 ∷ (result % 256 ∷ written out)
seen (Outcome.quitted status out) = 0 ∷ (status % 256 ∷ written out)
seen (Outcome.overflowed out) = 1 ∷ (0 ∷ written out)
seen _ = [ 2, 0 ]

meaning :
    Program → (is_open : ℕ → Bool) (contents : List (BitVec 8)) (inputs : List ℕ) (given : ℕ → ℕ) → List ℕ
meaning program is_open contents inputs given = elim program.functions [
  | [] ↦ [ 2, 0 ]
  | f ∷ _ ↦
      let world = world_of program {IMAGE} {TOP} (length inputs) in
      cond (leb (world.limit + f.size + 16) {TOP})
        (seen
          (evaluate world (simple_host is_open (asks is_open contents)) 12345 {FUEL} (record {{ pointer = {TOP} - 16; size = f.size }})
            f.body [] (entered ({TOP} - 16) 0 12345 (spilled_count f.parameters) given (first_bytes program inputs))))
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
    """What went to each file, how often, and the other calls, from `written`."""
    out, writes, asked = {1: b"", 2: b""}, 0, Counter()
    while values:
        file, size = values[:2]
        if file in out:
            out[file] += bytes(values[2:2 + size])
        assert file in out or not size
        values = values[2 + size:]
        if file >= ASKED:
            asked[divmod(file - ASKED, 2)] += 1
        else:
            writes += 1
    return out, writes, asked


def is_text(argument):
    """Lean gives a program its arguments as text, and puts other bytes where they aren't UTF-8."""
    try:
        argument.decode()
        return True
    except UnicodeDecodeError:
        return False


def run(command, is_open, folder=None, variables=(), **more):
    """How it ends, and what it writes to standard output and standard error. `folder` has its input, `in`."""
    def close():
        for file in (1, 2):
            if file not in is_open:
                os.close(file)
    with open(Path(folder) / "in" if folder else os.devnull, "rb") as given:
        got = subprocess.run(command, stdin=given, capture_output=True, preexec_fn=close, timeout=60, cwd=folder,
                             env=dict(v.split(b"=") for v in variables), **more)
    return got.returncode, got.stdout, got.stderr


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    programs = [program(r) for _ in range(count)]
    text, names, places = HEADER, [], []
    for i, (functions, initial, is_open, arguments, variables, contents) in enumerate(programs):
        # The headers, and some bytes of the code and of what follows
        places.append([r.randrange(500) for _ in range(8)] + [4096 + r.randrange(2000) for _ in range(8)]
                      + [r.randrange(4096, 32768) for _ in range(8)] + [16384 + r.randrange(SIZE) for _ in range(8)])
        test = "".join(f"cond (eqb (n % 2 ^ 32) {f}) true (" for f in is_open) + "false" + ")" * len(is_open)
        inputs, second = input_bytes([b"program", *arguments], variables)
        given = f"λ i. cond (eqb i 0) {len(arguments) + 1 + (r.getrandbits(32) << 32)} (cond (eqb i 1) {TOP} {second})"
        text += (f"\nprogram{i} : Program\nprogram{i} = record {{\n  functions = {listed(functions)};\n"
                 f"  initial = {listed([f'{b} # 8' for b in initial])};\n  size = {SIZE + 16};\n"
                 f"  statics = {listed(STATICS)};\n}}\n"
                 f"\npieces{i} : List ℕ\npieces{i} = pieces program{i}\n"
                 f"\nmeaning{i} : List ℕ\nmeaning{i} = meaning program{i} (λ n. {test}) {listed([f'{b} # 8' for b in contents])}\n    {listed(list(inputs))} ({given})\n"
                 f"\nbytes{i} : List ℕ\nbytes{i} = bytes_at program{i} {listed(places[-1])}\n")
        names += [f"pieces{i}", f"meaning{i}", f"bytes{i}"]
    out = numbers(text, names)
    problems, returned, trapped, writes, on_model, words, asked = [], 0, 0, 0, 0, 0, Counter()
    with tempfile.TemporaryDirectory() as folder:
        kernel = Path(folder) / "kernel"
        subprocess.run(["clang", "-O1", "-o", kernel, here / "../../../arm64-model/test/kernel.c"], check=True)
        for i, (functions, _, is_open, arguments, variables, contents) in enumerate(programs):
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
            wrote, n, more = events(rest)
            asked += more
            meant = (-signal.SIGTRAP if kind else result, wrote[1], wrote[2])
            (Path(folder) / "in").write_bytes(contents)
            got = run([b"program", *arguments], is_open, folder, variables, executable=path)
            if got != meant:
                problems.append((i, f"macOS: {got}, meaning: {meant}"))
            if is_open == [1, 2] and model.exists() and on_model < 20 and all(map(is_text, arguments)):
                on_model += 1
                got = run([kernel, model, path, *arguments], is_open, folder, variables)
                if got != ((133, *meant[1:]) if kind else meant):
                    problems.append((i, f"model: {got}, meaning: {meant}"))
            returned, trapped, writes, words = returned + (not kind), trapped + kind, writes + n, words + pieces[5]
    # The program of src/Example/Echo.antt
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "echo"
        subprocess.run([here / "build.py", "Example.Echo", "echo", path], check=True)
        for given, arguments, meant in (b"some input", ["a", "b"], (3, b"some input")), (b"", [], (1, b"")), (bytes(99), ["a"] * 299, (44, bytes(16))):
            got = subprocess.run([path, *arguments], input=given, capture_output=True)
            if (got.returncode, got.stdout) != meant:
                problems.append(("echo", f"For {given} and {len(arguments)} arguments it gives {got}"))
        if subprocess.run([path, "a"], preexec_fn=lambda: os.close(0), capture_output=True).returncode != 1:
            problems.append(("echo", "It doesn't exit with 1 if it can't read."))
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
    print("other calls that succeed and that fail: "
          + ", ".join(f"{n}: {asked[n, 0]}, {asked[n, 1]}" for n in sorted({n for n, _ in asked})))
    for i, what in problems[:3]:
        print(i, what, programs[i] if isinstance(i, int) else "")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
