#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compares Rattle's operations on floating-point numbers with clang's: floats.py SEED COUNT.

For each operation of MIR, on both formats, and for each conversion between them and the integers, this makes a function
of MIR. `../front/` translates them, the backend compiles them, and this Mac runs each on COUNT operands, of which many
are special numbers or close to each other. The functions of ../../apple/runtime/rattle.h, which clang compiles, say what
is expected. Which NaN a result is doesn't matter, but for `canonical`. It exits with 1 if anything differs."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent.parent
antt = here / "../../../antt/target/release/antt"
front = here / "front"

FORMATS = (32, 64)
MODED = {"add": "fadd", "sub": "fsub", "mul": "fmul", "div": "fdiv", "rem": "frem", "min": "fmin", "max": "fmax",
         "minimum": "fminimum", "maximum": "fmaximum"}
TESTS = ("eq", "ne", "lt", "le", "gt", "ge")
WHOLE = {"toward_zero": "ftrunc", "toward_negative": "ffloor", "toward_positive": "fceil", "ties_away": "fround",
         "ties_even": "froundeven"}
WIDTHS = (8, 16, 32, 64, 128)


def operations():
    """The name of each, its parameters' types and its result's, the value in MIR, and what C says of `a`, `b` and `c`.
    `l` and `h` are the words of an integer of 128 bits."""
    for f in FORMATS:
        x = f"(M.Ty.float binary{f})"
        for name, c in MODED.items():
            yield f"{name}{f}", [x, x], x, f"M.binary (M.{name} M.any_nan) {x} a b", f"{c}{f}(a, b)"
        for name in TESTS:
            yield f"{name}{f}", [x, x], "M.Ty.bool", f"M.binary M.{name} {x} a b", f"f{name}{f}(a, b)"
        yield f"copy_sign{f}", [x, x], x, f"M.binary M.copy_sign {x} a b", f"fcopysign{f}(a, b)"
        yield f"mul_add{f}", [x, x, x], x, f"M.mul_add M.any_nan {x} a b c", f"fma{f}(a, b, c)"
        yield f"sqrt{f}", [x], x, f"M.unary (M.sqrt M.any_nan) {x} a", f"fsqrt{f}(a)"
        yield f"neg{f}", [x], x, f"M.unary M.neg {x} a", f"b{f}(-f{f}(a))"
        yield f"abs{f}", [x], x, f"M.unary (M.abs M.strict) {x} a", f"a & {(1 << f - 1) - 1}ul"
        yield f"is_nan{f}", [x], "M.Ty.bool", f"M.unary M.is_nan {x} a", f"fisnan{f}(a)"
        nan = 0x7FC00000 if f == 32 else 0x7FF8 << 48
        yield f"canonical{f}", [x], x, f"M.unary M.canonical {x} a", f"fisnan{f}(a) ? {nan}ul : a"
        for way, c in WHOLE.items():
            yield f"{way}{f}", [x], x, f"M.unary (M.to_whole M.any_nan {way}) {x} a", f"{c}{f}(a)"
        other = 96 - f
        yield f"convert{f}", [x], f"(M.Ty.float binary{other})", \
            f"M.rounding_cast M.any_nan {x} (M.Ty.float binary{other}) a", f"fconvert{f}(a)"
        for n in WIDTHS:
            for sign in "iu":
                ty = f"(M.Ty.int M.{sign}{n})"
                yield f"{sign}{n}_to{f}", [ty], x, f"M.rounding_cast M.strict {ty} {x} a", \
                    f"f{f}from{sign}{'128(l, h)' if n == 128 else '64(a)'}"
                yield f"to_{sign}{n}from{f}", [x], ty, f"M.saturating_cast {x} {ty} a", f"{sign}from{f}(a, {n})"


HEADER = """from Prim.Native.Nat use ℕ
from Prim.Native.String use String
from RattleArm64.Assembly use compile_program
from RattleArm64.Functions use Function, Statement, start_of
from RattleArm64Front.Draft use Drafted
from RattleArm64Front.Emit use rows
from RattleArm64Front.Link use absent, function
from RattleArm64Front.Lower use anywhere, drafted
from RattleArm64Front.Runtime use runtime
from RattleIeee.Arithmetic use
    ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
use RattleLanguage.Syntax as M
from RattleLanguage.Target use x86_64
from RattleLanguage.Types use Declarations
from RattleMini.Linker.Directory use no_entries
use RattleMini.Words
use X86.Std.BitVec
from native.List use length
from std.Bool use true
from std.List use List, [], map, ◌++◌, ◌∷◌
from std.Option use none, some

declarations : Declarations
declarations = record {
  target = x86_64;
  limits = record { max_type_depth = 8 };
  types = λ _. none;
  impls = λ _. none;
  any_trait = 0;
  thread_locals = λ _. none;
}

-- One that is left out has a `trap` instead.
made : List M.Ty → M.Ty → M.Rvalue → Function
made parameters result it =
    let n = length parameters in
    let source : M.Function = record {
      generics = record { parameter_count = 0; terms = [] };
      parameters = parameters;
      result = result;
      variables = [ result ];
      body = M.seq (M.assign n it) (M.seq (M.return (M.copy n)) M.skip);
    } in
    function no_entries [] (
      elim (drafted declarations anywhere source (record { id = 0; generic_args = [] })) [
        | some f ↦ f
        | none ↦ absent n
      ])

a b c : M.Operand
a = M.copy 0
b = M.copy 1
c = M.copy 2
""".replace("a b c : M.Operand\na =", "a : M.Operand\na =").replace("\nb =", "\n\nb : M.Operand\nb =").replace(
    "\nc =", "\n\nc : M.Operand\nc =")

RUN = r"""
#include <stdio.h>
#include <stdlib.h>
#include "rattle.h"
extern W enter(const void *code, const W *given);
extern const char code[];
static W state;
static W next(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x2545F4914F6CDD1Dul; }
static W few(W n) { return next() % n; }
// The bits of a number, which is often a special one, or one that is close to a whole number or to `other`
static W number(int bits, W other) {
  int fraction = bits == 32 ? 23 : 52, exponent = bits - 1 - fraction;
  W most = (1ul << exponent) - 1, sign = few(2) << (bits - 1), all = bits == 32 ? 0xFFFFFFFFul : ~0ul;
  W low = next() & ((1ul << fraction) - 1);
  int cut = few(fraction + 1);
  switch (few(8)) {
    case 0: { W special[] = {0, 1, 1ul << fraction, most << fraction, (most << fraction) + 1, (most << fraction) - 1,
                             (most << fraction) + (1ul << (fraction - 1)) + few(9), low, (1ul << fraction) - 1};
              return sign | special[few(9)]; }
    case 1: case 2: case 3: return sign | (most / 2 - 3 + few(135)) << fraction | low >> cut << cut;
    case 4: return other & all;
    case 5: return (other + few(5) - 2 + (few(8) << fraction)) & all;
    case 6: return sign | few(most) << fraction | low >> cut << cut;
    default: return next() & all;
  }
}
static W2 integer(int bits, int is_signed) {
  W2 it = (W2)next() << 64 | next();
  it >>= few(128);
  if (few(4) == 0) it = (W2)1 << few(128);
  it += few(5); it -= 2;
  if (few(2)) it = -it;
  int unused = 128 - bits;
  return is_signed ? (W2)((I2)(it << unused) >> unused) : it << unused >> unused;
}
static int is_nan(W a, int bits) { return bits == 32 ? fisnan32(a) : fisnan64(a); }
static int failed;
static void differs(const char *name, const W *given, W got, W more, W want, W other) {
  if (!failed++) printf("%s(%#llx, %#llx, %#llx) = %#llx %#llx, and not %#llx %#llx\n", name, given[0], given[1], given[2], got, more, want, other);
}
"""

ENTER = """
.text
.globl _enter
.p2align 2
_enter:
  sub sp, sp, #112
  stp x19, x20, [sp]
  stp x21, x22, [sp, #16]
  stp x23, x24, [sp, #32]
  stp x25, x26, [sp, #48]
  stp x27, x28, [sp, #64]
  stp x29, x30, [sp, #80]
  mov x16, x0
  mov x17, x1
  sub x26, sp, #16, lsl #12
  ldp x0, x1, [x17]
  ldp x2, x3, [x17, #16]
  blr x16
  ldp x19, x20, [sp]
  ldp x21, x22, [sp, #16]
  ldp x23, x24, [sp, #32]
  ldp x25, x26, [sp, #48]
  ldp x27, x28, [sp, #64]
  ldp x29, x30, [sp, #80]
  add sp, sp, #112
  ret
.globl _code
.p2align 2
_code:
"""


def test_of(operation, start, count):
    """The loop in C that runs one operation"""
    name, parameters, result, _, expected = operation
    out = f'  failed = 0;\n  for (long i = 0; i < {count}; i++) {{\n    W given[4] = {{0}}, l = 0, h = 0, two[2] = {{0}}, a = 0, b = 0, c = 0;\n'
    for k, (letter, ty) in enumerate(zip("abc", parameters)):
        if "float" in ty:
            out += f"    {letter} = given[{k}] = number({ty[-3:-1]}, {'abc'[k - 1] if k else 'next()'});\n"
        else:
            sign, n = re.search(r"M\.([iu])(\d+)", ty).groups()
            out += f"    W2 it = integer({n}, {int(sign == 'i')});\n    l = it; h = it >> 64; a = l;\n"
            out += "    W pair_of[2] = {l, h}; given[0] = (W)pair_of;\n" if n == "128" else "    given[0] = a;\n"
    call = f"enter(code + 4 * {start}, given)"
    if "128" in result:
        out += (f"    given[{len(parameters)}] = (W)two;\n    {call};\n    W2 want = {expected};\n"
                f'    if (two[0] != (W)want || two[1] != (W)(want >> 64)) differs("{name}", given, two[0], two[1], want, want >> 64);\n')
    else:
        same = "got == want"
        if "float" in result:
            n = result[-3:-1]
            out += f"    W want = {expected}, got = {call};\n"
            same = f"got == want || (got >> {int(n) - 1} >> 1 == 0 && is_nan(got, {n}) && is_nan(want, {n}))"
            if name.startswith("canonical"):
                same = "got == want"
        elif "bool" in result:
            out += f"    W want = {expected}, got = {call};\n"
        else:
            n = int(re.search(r"\d+", result)[0])
            out += f"    W mask = ~0ul >> {64 - n}, want = (W)({expected}) & mask, got = {call} & mask;\n"
        out += f'    if (!({same})) differs("{name}", given, got, 0, want, 0);\n'
    return out + f'  }}\n  if (failed) wrong++, printf("  {name}: %d differ\\n", failed);\n'


def compiled(all_of_them):
    """The words of the code, and where each operation's function starts"""
    text = HEADER + "\nall : List Function\nall =\n    runtime 0 true (Statement.run RattleMini.Words.skip) none 0 ++ [\n"
    text += ",\n".join(f"      made [ {', '.join(p)} ] {r} ({it})" for _, p, r, it, _ in all_of_them)
    text += """
    ]

code : List (List ℕ)
unfolding BitVec.toNat
code = rows 1000 (
    elim (compile_program (λ _. some 0) all) [ some words ↦ map BitVec.toNat words | none ↦ [] ])

starts : List ℕ
starts = map (start_of (λ _. some 0) all) (List.range (length all))
"""
    text = text.replace("use X86.Std.BitVec\n", "use X86.Std.BitVec\nuse X86.Std.List\n")
    path, lib = front / "src/Random.antt", front / "src/Lib.antt"
    old = lib.read_text()
    try:
        path.write_text(text)
        lib.write_text(old + "pub mod Random\n")
        out = []
        for name in ("code", "starts"):
            got = subprocess.run([antt, "nf", "src/Random.antt", name], cwd=front, capture_output=True, text=True)
            if got.returncode:
                why = subprocess.run([antt, "check", "src/Random.antt"], cwd=front, capture_output=True, text=True)
                raise SystemExit((why.stdout + why.stderr)[:3000] + got.stdout[:2000] + got.stderr[:2000])
            out.append([int(n) for n in re.findall(r"\d+", got.stdout)])
        return out[0], out[1][-len(all_of_them):]
    finally:
        path.unlink(missing_ok=True)
        lib.write_text(old)


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    every = list(operations())
    code, starts = compiled(every)
    if not code:
        raise SystemExit("The functions do not compile.")
    text = RUN + f"int main(void) {{\n  state = {seed * 2654435761 + 88172645463325252 & (1 << 64) - 1}ul;\n  int wrong = 0;\n"
    text += "".join(test_of(it, start, count) for it, start in zip(every, starts))
    text += f'  printf("{len(every)} operations on floating-point numbers, {count} operands each, %d differ from clang\\n", wrong);\n'
    text += "  return wrong != 0;\n}\n"
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        (folder / "main.c").write_text(text)
        (folder / "code.s").write_text(ENTER + "".join(f"  .long {w}\n" for w in code))
        # Without `-ffp-contract=off`, clang may join a product and a sum.
        subprocess.run(["clang", "-O1", "-ffp-contract=off", "-arch", "arm64", "-I", here / "../apple/runtime", "-o", "run",
                        "main.c", "code.s"], cwd=folder, check=True)
        return subprocess.run([folder / "run"]).returncode


if __name__ == "__main__":
    sys.exit(main())
