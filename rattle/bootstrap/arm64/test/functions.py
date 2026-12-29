#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs compiled functions on this Mac: functions.py SEED COUNT.

Makes random programs of a few functions that call each other, has AnTT compile them, runs the machine words, and
compares the result and the data with what AnTT says that the program means. Some programs run out of stack, and must
trap then. It also checks that X19 to X29 and SP come back as they were. It exits with 1 if anything differs."""
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from programs import BINARY, START, THREAD, UNARY, antt, here, number

SIZE = 256  # bytes of data
IMAGE, OFFSET, OLD = START + 64, 40, 0x7_0000_1230
TOP = START + 0x20000  # where SP is at first
FUEL = 3000
SLOTS = 4  # words of its own that a function has, of which the last two count loops


FORMATS = ("binary32", "binary64")


def floating(r):
    """An operation on floating-point numbers, how many operands it takes, and of which kind each is"""
    f = r.choice(FORMATS)
    kind = r.randrange(8)
    if kind < 2:
        op = r.choice(("add", "subtract", "multiply", "divide", "least", "greatest"))
        return f"(Operation.arithmetic Arithmetic.{op} {f})", [f, f]
    if kind == 2:
        return f"(Operation.compare Comparison.{r.choice(('is_equal', 'is_less', 'is_at_most'))} {f})", [f, f]
    if kind == 3:
        return f"(Operation.multiply_add {f})", [f, f, f]
    if kind == 4:
        return r.choice(((f"(Operation.root {f})", [f]), ("Operation.widen", ["binary32"]), ("Operation.narrow", ["binary64"])))
    if kind == 5:
        way = r.choice(("ties_even", "ties_away", "toward_zero", "toward_positive", "toward_negative"))
        return f"(Operation.whole {way} {f})", [f]
    signed = r.choice(("true", "false"))
    if kind == 6:
        return f"(Operation.from_integer {signed} {f})", ["integer"]
    return f"(Operation.to_integer {signed} {f})", [f]


def bits(r, f):
    """The bits of a number, which is often a special one or one that is close to a whole number"""
    exponent, fraction = (8, 23) if f == "binary32" else (11, 52)
    sign, most = r.randrange(2) << (exponent + fraction), (1 << exponent) - 1
    kind = r.randrange(6)
    if kind == 0:
        special = (0, 1, 1 << fraction, most << fraction, (most << fraction) + 1, (most << fraction) + (1 << fraction - 1))
        return sign + r.choice(special)
    if kind < 4:  # not far from 1
        few = r.randrange(fraction + 1)
        return sign + ((most // 2 + r.randrange(-3, 66)) << fraction) + (r.getrandbits(fraction) >> few << few)
    return r.getrandbits(1 + exponent + fraction)


class Maker:
    """Makes the body of one function. Every read is of something written before: a function's parameters, its own words,
    which it sets first, or data. So nothing depends on where calls return to, which the stack also holds."""
    first = 0  # the first function that others may call

    def __init__(self, r, me, functions):
        self.r, self.me, self.functions = r, me, functions  # `functions` has how many parameters each has
        self.parameters = functions[me]
        self.registers = min(self.parameters, 8)
        self.most = 0  # arguments left on the stack
        self.calls = 0

    def slot(self, i):
        return f"(Word.below {8 * (self.registers + 1 + i)})"

    def parameter(self, i):
        return f"(Word.load Bits64 (Word.below {8 * (i + 1)}))" if i < 8 else f"(Word.load Bits64 (Word.above {8 * i - 48}))"

    def at(self, i):
        """The address of byte `i` of the data"""
        return f"(Word.number {START + i})"

    def data(self, size=8):
        r = self.r
        if r.random() < 0.3:
            return f"(Word.binary Binary.add {self.at(0)} (Word.binary Binary.and {self.word(1)} (Word.number 127)))"
        return self.at(r.randrange(SIZE - size + 1))

    def word(self, depth):
        r = self.r
        kind = r.randrange(9) if depth else r.randrange(5)
        if kind == 0:
            return f"(Word.number {number(r)})"
        if kind < 3:
            return self.parameter(r.randrange(self.parameters))
        if kind == 3:
            return f"(Word.load Bits64 {self.slot(r.randrange(SLOTS))})"
        if kind == 4:
            return r.choice((self.slot(0), "Word.thread_pointer", "(Word.address_of (Item.static_item 0))",
                             f"(Word.load Bits8 {self.at(r.randrange(SIZE))})"))
        if kind == 5:
            return f"(Word.unary {r.choice(UNARY)} {self.word(depth - 1)})"
        if kind == 6:
            return f"(Word.load Bits64 {self.data()})" if depth > 1 else self.word(0)
        a, b = self.word(depth - 1), self.word(depth - 1)
        op = r.choice(BINARY)
        if op in ("divide", "remainder"):
            b = f"(Word.binary Binary.or {b} (Word.number 1))"
        return f"(Word.binary Binary.{op} {a} {b})"

    def store(self, to, value):
        return f"(Statement.run (Command.store Bits64 {to} {value}))"

    def number(self, kind):
        r = self.r
        if kind == "integer" or r.random() < 0.3:
            return self.word(r.choice((0, 1, 2)))
        return f"(Word.number {bits(r, kind)})"

    def compute(self):
        op, kinds = floating(self.r)
        return f"(Statement.compute {op} [ {', '.join(self.number(k) for k in kinds)} ] {self.target()})"

    def share(self):
        """An atomic operation on the data, at a multiple of its size"""
        r = self.r
        op, others = r.choice((("load", 0), ("store", 1), ("swap", 1), ("add", 1), ("exchange", 2)))
        bits = r.choice((8, 16, 32, 64))
        size = bits // 8
        at = r.randrange(SIZE // size) * size
        # An exchange often finds what it wants.
        same = f"(Word.load Bits{bits} {self.at(at)})"
        given = [same if op == "exchange" and k == 0 and r.random() < 0.6 else self.word(1) for k in range(others)]
        return f"(Statement.share Atomic.{op} Bits{bits} [ {', '.join(given + [self.at(at)])} ] {self.target()})"

    def target(self):
        return self.slot(self.r.randrange(2)) if self.r.random() < 0.6 else self.data()

    def call(self):
        r = self.r
        self.calls += 1
        k = r.randrange(self.first, len(self.functions))
        # The first argument is how many calls deep the callee may still go.
        given = [f"(Word.binary Binary.subtract {self.parameter(0)} (Word.number 1))"]
        given += [self.word(r.choice((0, 1, 2))) for _ in range(self.functions[k] - 1)]
        self.most = max(self.most, len(given) - 8)
        call = f"(Statement.call {k} [ {', '.join(given)} ] {self.target()})"
        return f"(Statement.branch {self.parameter(0)} {call} {self.statement(0, 0, 0)})"

    def statement(self, depth, around, loops):
        """`around` is how many blocks and loops are around it, and `loops` how many loops."""
        r = self.r
        kind = r.randrange(9) if depth else r.randrange(3)
        if around and r.random() < 0.15:
            leave = f"(Statement.exit {r.randrange(around)})" if r.random() < 0.8 else f"(Statement.return {self.word(2)})"
            return f"(Statement.branch {self.word(1)} {leave} {self.statement(0, around, loops)})"
        if kind < 2:
            chance = r.random()
            return self.compute() if chance < 0.3 else self.share() if chance < 0.6 else self.store(self.target(), self.word(3))
        if kind == 2:
            n = r.randrange(40)
            return f"(Statement.run (Command.fill_bytes {self.at(r.randrange(SIZE - n))} {self.word(1)} (Word.number {n})))"
        if kind == 3:
            return f"(Statement.branch {self.word(2)} {self.statement(depth - 1, around, loops)} {self.statement(depth - 1, around, loops)})"
        if kind == 4:
            return f"(Statement.block {self.statement(depth - 1, around + 1, loops)})"
        if kind == 5 and loops < 2:
            count = self.slot(SLOTS - 1 - loops)
            now = f"(Word.load Bits64 {count})"
            less = self.store(count, f"(Word.binary Binary.subtract {now} (Word.number 1))")
            test = f"(Statement.branch {now} {less} (Statement.exit 0))"
            body = f"(Statement.then {test} {self.statement(depth - 1, around + 1, loops + 1)})"
            return f"(Statement.then {self.store(count, f'(Word.number {r.randrange(4)})')} (Statement.loop {body}))"
        if kind < 8 and self.calls < 2 and loops < 2:
            return self.call()
        return f"(Statement.then {self.statement(depth - 1, around, loops)} {self.statement(depth - 1, around, loops)})"

    def function(self):
        body = self.store(self.slot(0), self.parameter(0))
        for i in range(1, SLOTS):
            body = f"(Statement.then {body} {self.store(self.slot(i), self.parameter(self.r.randrange(self.parameters)))})"
        if self.r.random() < 0.8:
            body = f"(Statement.then {body} {self.call()})"
        for _ in range(self.r.randrange(1, 4)):
            body = f"(Statement.then {body} {self.statement(3, 0, 0)})"
        body = f"(Statement.then {body} (Statement.return {self.word(3)}))"
        size = 8 * (self.registers + SLOTS + max(self.most, 0) + self.r.randrange(3))
        self.size = size + size % 16
        return f"record {{ parameters = {self.parameters}; size = {self.size}; body = {body} }}"


def program(r):
    """The functions, the arguments of the first one, and how much stack there is."""
    counts = [r.randrange(1, 9)] + [r.randrange(1, 13) for _ in range(r.randrange(3))]
    makers = [Maker(r, k, counts) for k in range(len(counts))]
    functions = [m.function() for m in makers]
    given = [r.randrange(4)] + [number(r) % 2**64 for _ in range(counts[0] - 1)]
    few = makers[0].size + 16 + 16 * r.randrange(-1, 30)  # often not enough, and sometimes just enough
    return functions, given, few if r.random() < 0.4 else 0x10000


def known():
    """A program with twelve arguments, and its result, found without AnTT. The meaning and the code agree on where
    arguments go, so the other programs can't show that it's the wrong place."""
    arguments = [7 * i + 3 for i in range(12)]
    places = [f"(Word.below {8 * (i + 1)})" for i in range(8)] + [f"(Word.above {8 * i - 48})" for i in range(8, 12)]
    total = "(Word.number 0)"
    for i, place in enumerate(places):
        one = f"(Word.binary Binary.multiply (Word.load Bits64 {place}) (Word.number {10 ** i}))"
        total = f"(Word.binary Binary.add {total} {one})"
    inner = f"record {{ parameters = 12; size = 64; body = Statement.return {total} }}"
    call = f"(Statement.call 1 [ {', '.join(f'(Word.number {a})' for a in arguments)} ] (Word.below 16))"
    body = f"Statement.then {call} (Statement.return (Word.load Bits64 (Word.below 16)))"
    outer = f"record {{ parameters = 1; size = 48; body = {body} }}"
    return ([outer, inner], [0], 0x10000), sum(a * 10 ** i for i, a in enumerate(arguments))


HEADER = f"""from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from RattleArm64.Assembly use compile_program
from RattleArm64.Atomics use Atomic
from RattleArm64.Evaluate use Outcome, evaluate, simple_host
from RattleArm64.Floats use Arithmetic, Comparison, Operation
from RattleArm64.Functions use Function, Statement, spilled_count
from RattleIeee.Arithmetic use
    ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
from RattleArm64.Meaning use Bytes, World, alone, entered
use RattleMini.Item
from RattleMini.Item use Item
use RattleMini.Words
from RattleMini.Words use Binary, Command, Unary, Word
from X86.Init use BitVec, List
use X86.Std.BitVec
use X86.Std.List
from X86.Std.List use get?
from native.Bool use leb
from std.Bool use cond, false, true
from std.List use [], map, ◌∷◌
from std.Option use Option, none, some

first_byte : ℕ → ℕ
first_byte a = (a * 167 + a / 256 * 31 + 13) % 256

code : List Function → List ℕ
unfolding BitVec.toNat
code functions =
    elim (compile_program (λ _. some {OFFSET}) functions) [ some words ↦ map BitVec.toNat words | none ↦ [] ]

world : List Function → (room : ℕ) → World
world functions room = record {{
  functions = functions;
  places = λ _. some {OFFSET};
  image = {IMAGE};
  thread = {THREAD};
  limit = {TOP} - room;
  rights = λ _. record {{ may_read = λ _. true; may_write = λ _. true }};
  cells = alone λ _. record {{ may_read = λ _. true; may_write = λ _. true }};
  may_ask = false;
}}

argument : List ℕ → ℕ → ℕ
argument given n = elim (get? given n) [ some a ↦ a | none ↦ 0 ]

-- [1, the result, the data], [2] if there is no room, or [3] if something is wrong
seen : Outcome → List ℕ
seen (Outcome.returning result _ bytes) = 1 ∷ (result ∷ map (λ i. bytes ({START} + i)) (List.range {SIZE}))
seen (Outcome.overflowed _) = [ 2 ]
seen _ = [ 3 ]

meaning : List Function → (room : ℕ) → List ℕ → List ℕ
meaning functions room given = elim functions [
  | [] ↦ [ 3 ]
  | f ∷ rest ↦
      cond (leb (f.size + 16) room)
        (seen
          (evaluate (world (f ∷ rest) room) (simple_host (λ _. false) λ _ _ _ _. record {{ got = []; x0 = 1; failed = true }}) 12345 {FUEL}
            (record {{ pointer = {TOP} - 16; size = f.size }}) f.body []
            (entered ({TOP} - 16) {OLD} 12345 (spilled_count f.parameters) (argument given)
              first_byte)))
        [ 2 ]
]
"""

DRIVER = """
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <sys/wait.h>
#include <unistd.h>
typedef unsigned long word;
extern void enter(const void *code, const word *given, word limit, word image, word thread, word old, word top);
extern word after[13];
extern const void *const programs[];
extern const word given[][8], room[];
static void trapped(int signal, siginfo_t *info, void *context) {
  // The program's own trap is `brk #1`.
  _exit(*(unsigned *)((ucontext_t *)context)->uc_mcontext->__ss.__pc == 0xD4200020 ? 77 : 78);
}
int main(void) {
  word start = %dul, top = %dul, old = %dul;
  unsigned char *m = mmap((void *)start, 0x24000, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE | MAP_FIXED, -1, 0);
  if (m == MAP_FAILED) return 2;
  for (word a = start; a < start + 0x24000; a++) m[a - start] = (a * 167 + a / 256 * 31 + 13) %% 256;
  for (int i = 0; programs[i]; i++) {
    fflush(stdout);
    pid_t child = fork();
    if (!child) {
      static char other[65536];
      stack_t alternate = {.ss_sp = other, .ss_size = sizeof other};
      sigaltstack(&alternate, 0);
      struct sigaction action = {.sa_sigaction = trapped, .sa_flags = SA_ONSTACK | SA_SIGINFO};
      sigaction(SIGTRAP, &action, 0);
      sigaction(SIGSEGV, &action, 0);
      sigaction(SIGBUS, &action, 0);
      sigaction(SIGILL, &action, 0);
      alarm(2);
      enter(programs[i], given[i], top - room[i], %dul, %dul, old, top);
      int kept = after[11] == old && after[12] == top && after[8] == top - room[i] && after[9] == %dul && after[10] == %dul;
      for (int k = 1; k < 8; k++) kept &= after[k] == 1000 + k;
      printf("%%d %%lu ", kept ? 1 : 4, after[0]);
      for (int k = 0; k < %d; k++) printf("%%d ", m[k]);
      puts("");
      fflush(stdout);
      _exit(0);
    }
    int status;
    waitpid(child, &status, 0);
    if (!WIFEXITED(status) || WEXITSTATUS(status) == 78) puts("5");
    else if (WEXITSTATUS(status) == 77) puts("2");
  }
}
""" % (START, TOP, OLD, IMAGE, THREAD, IMAGE, THREAD, SIZE)

SAVED = "".join(f"  stp x{a}, x{a + 1}, [sp, #{8 * (a - 19)}]\n" for a in range(19, 31, 2))
ENTER = f"""
.text
.globl _enter
.p2align 2
_enter:
  sub sp, sp, #96
{SAVED}  adrp x9, _outside@PAGE
  mov x10, sp
  str x10, [x9, _outside@PAGEOFF]
  mov x16, x0
  mov x17, x1
  mov x26, x2
  mov x27, x3
  mov x28, x4
  mov x29, x5
  mov sp, x6
{"".join(f"  mov x{18 + k}, #{1000 + k}" + chr(10) for k in range(1, 8))}  ldp x0, x1, [x17]
  ldp x2, x3, [x17, #16]
  ldp x4, x5, [x17, #32]
  ldp x6, x7, [x17, #48]
  blr x16
  adrp x9, _after@PAGE
  add x9, x9, _after@PAGEOFF
  str x0, [x9]
{"".join(f"  str x{18 + k}, [x9, #{8 * k}]" + chr(10) for k in range(1, 12))}  mov x10, sp
  str x10, [x9, #96]
  adrp x9, _outside@PAGE
  ldr x10, [x9, _outside@PAGEOFF]
  mov sp, x10
{SAVED.replace("stp", "ldp")}  add sp, sp, #96
  ret
.zerofill __DATA,__bss,_outside,8,3
.globl _after
.zerofill __DATA,__bss,_after,104,3
"""


def evaluate(programs):
    # A module of the library for this run only
    path = here / "src/Random.antt"
    lib = here / "src/Lib.antt"
    old = lib.read_text()
    body = HEADER
    for i, (functions, given, room) in enumerate(programs):
        body += f"\nprogram{i} : List Function\nprogram{i} = [ {', '.join(functions)} ]\n"
        body += f"\ncode{i} : List ℕ\ncode{i} = code program{i}\n"
        body += f"\nmeaning{i} : List ℕ\nmeaning{i} = meaning program{i} {room} [ {', '.join(map(str, given))} ]\n"
    try:
        path.write_text(body)
        lib.write_text(old + "pub mod Random\n")
        out = []
        for i in range(len(programs)):
            for name in (f"code{i}", f"meaning{i}"):
                got = subprocess.run([antt, "nf", "src/Random.antt", name], cwd=here, capture_output=True, text=True)
                if got.returncode:
                    why = subprocess.run([antt, "check", "src/Random.antt"], cwd=here, capture_output=True, text=True)
                    print((why.stdout + why.stderr)[:3000])
                    raise SystemExit(got.stdout[:2000] + got.stderr[:2000])
                out.append([int(n) for n in re.findall(r"\d+", got.stdout)])
        return out[::2], out[1::2]
    finally:
        path.unlink(missing_ok=True)
        lib.write_text(old)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    first, result = known()
    programs = [first] + [program(r) for _ in range(count - 1)]
    codes, meanings = evaluate(programs)
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        text = ENTER + ".text\n"
        for i, code in enumerate(codes):
            text += f".p2align 2\nprogram{i}:\n" + "".join(f"  .long {w}\n" for w in code) + "  brk #2\n"
        text += ".section __DATA,__const\n.p2align 3\n.globl _programs\n_programs:\n"
        text += "".join(f"  .quad program{i}\n" for i in range(count)) + "  .quad 0\n.globl _given\n_given:\n"
        text += "".join(f"  .quad {n}\n" for _, given, _ in programs for n in (given + [0] * 8)[:8])
        text += ".globl _room\n_room:\n" + "".join(f"  .quad {room}\n" for *_, room in programs)
        (folder / "code.s").write_text(text)
        (folder / "main.c").write_text(DRIVER)
        subprocess.run(["clang", "-O1", "-arch", "arm64", "-o", "run", "main.c", "code.s"], cwd=folder, check=True)
        ran = subprocess.run([folder / "run"], capture_output=True, text=True, check=True).stdout.splitlines()
        ran = [[int(n) for n in line.split()] for line in ran]
    empty = sum(not code for code in codes)
    unclear = sum(m == [3] for m in meanings)
    differ = [i for i in range(count) if len(ran) != count or ran[i] != meanings[i]]
    if ran[0][:2] != [1, result] or meanings[0][:2] != [1, result]:
        differ = sorted({0, *differ})
    print(f"{count} programs, {sum(map(len, codes))} instructions, {sum(m[0] == 1 for m in meanings)} return, "
          f"{sum(m == [2] for m in meanings)} run out of stack, {empty} without code, {unclear} without a meaning, "
          f"{len(differ)} differ")
    for i in differ[:3]:
        print(programs[i], codes[i], ran[i][:12], meanings[i][:12])
    return 1 if differ or empty or unclear or len(ran) != count else 0


if __name__ == "__main__":
    sys.exit(main())
