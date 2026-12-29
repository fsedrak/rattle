#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs compiled commands on this Mac: programs.py SEED COUNT.

Makes random commands, has AnTT compile them, runs the machine words, and compares all memory with what AnTT says
that the commands mean. It exits with 1 if anything differs."""
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent.parent
antt = here / "../../../antt/target/release/antt"
SIZE = 512  # bytes of memory, with the frame's pointer in the middle
START = 0x90_0000_0000
POINTER, IMAGE, THREAD = START + SIZE // 2, START + 64, 0x1234_5678_9ABC_DEF0
OFFSET = 40  # of each item

UNARY = [f"({k} {w})" for k in ("Unary.zero_extend", "Unary.sign_extend_from") for w in ("Bits8", "Bits16", "Bits32", "Bits64")]
UNARY += ["Unary.leading_zeros", "Unary.trailing_zeros", "Unary.count_ones"]
BINARY = """add subtract multiply multiply_high divide remainder and or xor shift_left shift_right shift_right_signed is_equal
is_below is_less""".split()
WIDTHS = {"Bits8": 1, "Bits16": 2, "Bits32": 4, "Bits64": 8}


def number(r):
    kind = r.randrange(6)
    if kind == 0:
        return r.randrange(4)
    if kind == 1:
        return 2**64 - 1 - r.randrange(4)
    if kind == 2:
        return 1 << r.randrange(64)
    if kind == 3:
        return r.getrandbits(16) << (16 * r.randrange(4))
    return r.getrandbits(r.choice((8, 16, 32, 64, 70)))


def count(r, most):
    """A number of bytes, often zero, or near a multiple of eight."""
    n = r.choice((0, 1, 7, 8, 9, 16, 23, r.randrange(1, 64), r.randrange(1, 200)))
    return min(n, most)


def place(r, at):
    at -= SIZE // 2
    return f"(Word.below {-at})" if at < 0 else f"(Word.above {at})"


def two_places(r, n):
    """Two places for `n` bytes that often overlap."""
    a = r.randrange(SIZE - n + 1)
    near = a + r.randrange(-20, 21)
    return a, near if r.random() < 0.6 and 0 <= near <= SIZE - n else r.randrange(SIZE - n + 1)


def compare(r, depth):
    n = count(r, 100)
    a, b = two_places(r, n)
    size = f"(Word.number {n})"
    if depth and r.random() < 0.3:  # one that the program computes
        size = f"(Word.binary Binary.and {word(r, 1)} (Word.number {2 ** r.randrange(6) - 1}))"
        a, b = min(a, SIZE - 32), min(b, SIZE - 32)
    return f"(Word.compare_bytes {place(r, a)} {place(r, b)} {size})"


def alike(r):
    """Compares bytes that are the same but for one, which is often the last, or the first that doesn't count."""
    half = SIZE // 2
    n = count(r, 100)
    a = r.randrange(half - n)
    at = r.choice((a + n, a + n, a + max(n, 1) - 1, r.randrange(a, a + n + 1)))
    same = f"(Command.copy {half} (Word.above 0) (Word.below {half}))"
    byte = f"(Word.unary Unary.count_ones (Word.load Bits8 {place(r, at)}))"  # nearly always another byte
    change = f"(Command.store Bits8 {place(r, half + at)} {r.choice((byte, word(r, 1)))})"
    sides = [place(r, a), place(r, half + a)]
    r.shuffle(sides)
    result = f"(Command.store Bits64 {place(r, r.randrange(SIZE - 7))} (Word.compare_bytes {' '.join(sides)} (Word.number {n})))"
    return f"(Command.then {same} (Command.then {change} {result}))"


def bulk(r):
    kind = r.randrange(5)
    n = count(r, 200)
    if kind == 0:  # apart, or the same
        a, b = two_places(r, n)
        if a != b and abs(a - b) < n:
            b = a + n if a + 2 * n <= SIZE else a - n if a >= n else a
        return f"(Command.copy {n} {place(r, a)} {place(r, b)})"
    if kind == 1:
        a, b = two_places(r, n)
        return f"(Command.move_bytes {place(r, a)} {place(r, b)} (Word.number {n}))"
    if kind == 2:
        a = r.randrange(SIZE - n + 1)
        return f"(Command.fill_bytes {place(r, a)} {word(r, 1)} (Word.number {n}))"
    if kind == 3:
        size = r.choice((1, 1, 2, 3, 4, 7, 7, 7, 8, 8, 9, 16, 24))
        times = r.randrange(1, 200 // size + 1)
        return f"(Command.spread {place(r, r.randrange(SIZE - size * times + 1))} {size} {times})"
    return alike(r)


def address(r, size, depth):
    if r.random() < 0.3 and depth:  # one that depends on a computed word
        return (f"(Word.binary Binary.add (Word.below {SIZE // 2}) "
                f"(Word.binary Binary.and {word(r, depth - 1)} (Word.number 255)))")
    if r.random() < 0.1:
        return "(Word.address_of (Item.static_item spot))"
    at = r.randrange(SIZE - size + 1) - SIZE // 2
    return f"(Word.below {-at})" if at < 0 else f"(Word.above {at})"


def word(r, depth):
    kind = r.randrange(12) if depth else r.randrange(3)
    if depth and r.random() < 0.04:
        return compare(r, depth - 1)
    if kind < 2:
        return f"(Word.number {number(r)})"
    if kind == 2 or kind == 3:
        w = r.choice(list(WIDTHS))
        return f"(Word.load {w} {address(r, WIDTHS[w], depth and depth - 1)})"
    if kind == 4:
        return r.choice(["Word.thread_pointer", "(Word.address_of (Item.static_item spot))", "(Word.below 8)", "(Word.above 24)"])
    if kind < 7:
        return f"(Word.unary {r.choice(UNARY)} {word(r, depth - 1)})"
    if kind == 7:
        return f"(Word.choose {test(r, depth - 1)} {word(r, depth - 1)} {word(r, depth - 1)})"
    op = r.choice(BINARY)
    a, b = word(r, depth - 1), word(r, depth - 1)
    if op in ("divide", "remainder"):
        b = f"(Word.binary Binary.or {b} (Word.number 1))"
    if op == "shift_right_signed" and r.random() < 0.6:  # often negative
        a = f"(Word.binary Binary.or {a} (Word.number {2**63}))"
    if op.startswith("is_") and r.random() < 0.3:
        b = a
    return f"(Word.binary Binary.{op} {a} {b})"


def test(r, depth):
    return r.choice([word(r, depth), f"(Word.binary Binary.is_less {word(r, depth)} {word(r, depth)})", "(Word.number 0)"])


def command(r, depth):
    if r.random() < 0.35:
        return bulk(r)
    kind = r.randrange(6) if depth else r.randrange(2)
    if kind == 0:
        w = r.choice(list(WIDTHS))
        return f"(Command.store {w} {address(r, WIDTHS[w], 1)} {word(r, 4)})"
    if kind == 1:
        return f"(Command.store_long {address(r, 16, 1)} {word(r, 3)} {word(r, 3)})"
    if kind == 2:
        return f"(Command.branch {test(r, 2)} {command(r, depth - 1)} {command(r, depth - 1)})"
    if kind == 3 and r.random() < 0.2:
        return "Command.skip"
    return f"(Command.then {command(r, depth - 1)} {command(r, depth - 1)})"


def first_byte(a):
    return (a * 167 + a // 256 * 31 + 13) % 256


HEADER = f"""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from RattleArm64.Assembly use compile
use RattleMini.Item
from RattleMini.Item use Item
use RattleMini.Words
from RattleMini.Words use Binary, Command, Unary, Word
from RattleLanguage.Syntax use StaticId
from RattleMiniProof.Machine.Meaning use Frame, after
from X86.Init use BitVec, List
use X86.Std.BitVec
use X86.Std.List
from std.List use [], map, ◌∷◌
from std.Option use Option, none, some

spot : StaticId
spot = SPOT

frame : Frame
frame = record {{ pointer = {POINTER}; image = {IMAGE}; thread = {THREAD}; places = λ _. some {OFFSET} }}

first_byte : ℕ → ℕ
first_byte a = (a * 167 + a / 256 * 31 + 13) % 256

code : Command → List ℕ
unfolding BitVec.toNat
code c = elim (compile frame.places c) [ some words ↦ map BitVec.toNat words | none ↦ [] ]

memory : Command → List ℕ
memory c = map (λ i. after frame c first_byte ({START} + i)) (List.range {SIZE})
"""

DRIVER = """
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
extern void enter(const void *code, unsigned long pointer, unsigned long thread, unsigned long image);
extern const void *const programs[];
int main(void) {
  unsigned char *m = mmap((void *)%dul, 16384, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE | MAP_FIXED, -1, 0);
  if (m == MAP_FAILED) return 2;
  for (int i = 0; programs[i]; i++) {
    for (unsigned long k = 0; k < %d; k++) {
      unsigned long a = (unsigned long)m + k;
      m[k] = (a * 167 + a / 256 * 31 + 13) %% 256;
    }
    enter(programs[i], %dul, %dul, %dul);
    for (int k = 0; k < %d; k++) printf("%%d ", m[k]);
    puts("");
  }
}
""" % (START, SIZE, POINTER, THREAD, IMAGE, SIZE)

ENTER = """
.text
.globl _enter
.p2align 2
_enter:
  stp x29, x30, [sp, #-32]!
  stp x27, x28, [sp, #16]
  mov x16, x0
  mov x29, x1
  mov x28, x2
  mov x27, x3
  blr x16
  ldp x27, x28, [sp, #16]
  ldp x29, x30, [sp], #32
  ret
"""


def lists(text):
    return [[int(n) for n in re.findall(r"\d+", line)] for line in text]


def evaluate(commands):
    # A module of the library for this run only
    path = here / "src/Random.antt"
    lib = here / "src/Lib.antt"
    old = lib.read_text()
    body = HEADER.replace("SPOT", "0") + "\n"
    for i, c in enumerate(commands):
        body += f"\ncommand{i} : Command\ncommand{i} = {c}\n\ncode{i} : List ℕ\nunfolding command{i} code memory\ncode{i} = code command{i}\n"
        body += f"\nmemory{i} : List ℕ\nunfolding command{i} code memory\nmemory{i} = memory command{i}\n"
    try:
        path.write_text(body)
        lib.write_text(old + "pub mod Random\n")
        out = []
        for i in range(len(commands)):
            for name in (f"code{i}", f"memory{i}"):
                got = subprocess.run([antt, "nf", "src/Random.antt", name], cwd=here, capture_output=True, text=True)
                if got.returncode:
                    why = subprocess.run([antt, 'check', 'src/Random.antt'], cwd=here, capture_output=True, text=True)
                    print((why.stdout + why.stderr)[:3000])
                    raise SystemExit(got.stdout + got.stderr)
                out.append([int(n) for n in re.findall(r"\d+", got.stdout)])
        return out[::2], out[1::2]
    finally:
        path.unlink(missing_ok=True)
        lib.write_text(old)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    commands = [command(r, 2) for _ in range(count)]
    codes, memories = evaluate(commands)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        text = ENTER
        for i, code in enumerate(codes):
            text += f".p2align 2\nprogram{i}:\n" + "".join(f"  .long {w}\n" for w in code) + "  ret\n"
        table = "".join(f"  .quad program{i}\n" for i in range(count))
        text += f".section __DATA,__const\n.globl _programs\n.p2align 3\n_programs:\n{table}  .quad 0\n"
        (folder / "code.s").write_text(text)
        (folder / "main.c").write_text(DRIVER)
        subprocess.run(["clang", "-O1", "-arch", "arm64", "-o", "run", "main.c", "code.s"], cwd=folder, check=True)
        ran = lists(subprocess.run([folder / "run"], capture_output=True, text=True, check=True).stdout.splitlines())
    empty = sum(not code for code in codes)
    differ = [i for i in range(count) if ran[i] != memories[i]]
    changed = sum(m != [first_byte(START + k) for k in range(SIZE)] for m in memories)
    print(f"{count} commands, {sum(map(len, codes))} instructions, {changed} change memory, {empty} without code, "
          f"{len(differ)} differ")
    for i in differ[:3]:
        print(commands[i], codes[i], [(k, a, b) for k, (a, b) in enumerate(zip(ran[i], memories[i])) if a != b][:8])
    return 1 if differ or len(ran) != count or not changed else 0


if __name__ == "__main__":
    sys.exit(main())
