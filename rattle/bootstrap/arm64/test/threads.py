#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Runs programs with several threads on this Mac: threads.py [RUNS].

The first is `Example.Handoff`, whose executable is proved correct: here it must print its text each time, and be ended
by SIGPIPE if nobody reads it. The other has no proof of its own. It starts WORKERS threads that all count in one place
and in one more after that, where the first thread waits until they are done, and then checks the count. Each program runs
RUNS times (default 500), several at once. It exits with 1 if anything differs."""
import os
import signal
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from build import executable, here, numbers  # noqa: E402

WORKERS, ROUNDS, STACK = 8, 3000, 4096

# Below the frame's pointer, `below 8` has answers and `below 16` a counter. A worker's argument is at `below 8`.
COUNTING = f"""from Prim.Native.Nat use ℕ
from Rattle.assembler.specs.Instructions use Bits32, Bits64
from RattleArm64.Atomics use Atomic
from RattleArm64.Functions use Function, Statement
from RattleArm64.Program use Program, pieces
from RattleMini.Item use Item
from RattleMini.Words use Binary, Command, Word
from std.Bool use false, true
from std.List use List, [], ◌∷◌

both : Statement → Statement → Statement
both = Statement.then

place : ℕ → Word
place n = Word.address_of (Item.static_item n)

local : ℕ → Word
local n = Word.load Bits64 (Word.below n)

number : ℕ → Word
number = Word.number

set : ℕ → Word → Statement
set n word = Statement.run (Command.store Bits64 (Word.below n) word)

next : Statement
next = set 16 (Word.binary Binary.add (local 16) (number 1))

-- As often as `below 16` is not yet `times`
repeat : (times : ℕ) → Statement → Statement
repeat times body =
    both (set 16 (number 0)) (Statement.loop (
      Statement.branch (Word.binary Binary.is_equal (local 16) (number times)) (Statement.exit 0)
        (both body next)))

stack_at : (more : ℕ) → Word
stack_at more =
    Word.binary Binary.add (place 2)
      (Word.binary Binary.multiply (number {STACK}) (Word.binary Binary.add (local 16) (number more)))

main : Function
main = record {{
  parameters = 0;
  size = 544;
  body =
      both
        (repeat {WORKERS}
          (both
            (Statement.start 1 [ local 16, stack_at 0, stack_at 1, number 0, Word.below 544 ] (Word.below 8))
            (Statement.branch (local 8) (Statement.run Command.skip) (Statement.return (number 3)))))
        (both
          (Statement.loop (
            both (Statement.share Atomic.load Bits32 [ place 1 ] (Word.below 8)) (
              Statement.branch (Word.binary Binary.is_equal (local 8) (number {WORKERS})) (Statement.exit 0)
                (Statement.wait (place 1) (local 8) (number 0) (Word.below 8)))))
          (both (Statement.share Atomic.load Bits64 [ place 0 ] (Word.below 8)) (
            Statement.return (
              Word.binary Binary.is_equal (local 8) (number {ROUNDS * WORKERS * (WORKERS + 1) // 2})))));
}}

-- Counts by one more than its argument, each time.
worker : Function
worker = record {{
  parameters = 1;
  size = 32;
  body =
      both (set 24 (local 8)) (
        both
          (repeat {ROUNDS}
            (Statement.share Atomic.add Bits64 [ Word.binary Binary.add (local 24) (number 1), place 0 ]
              (Word.below 32)))
          (both (Statement.share Atomic.add Bits32 [ number 1, place 1 ] (Word.below 32)) (
            both (Statement.wake true (place 1) (Word.below 32)) (Statement.return (number 0)))));
}}

counting : Program
counting = record {{
  functions = [ main, worker ];
  initial = [];
  size = {(WORKERS + 1) * STACK};
  statics = [ 0, 8, {STACK} ];
}}

all : List ℕ
all = pieces counting
"""


def run(path):
    try:
        got = subprocess.run([path], capture_output=True, timeout=60)
        return got.returncode, got.stdout, got.stderr
    except subprocess.TimeoutExpired:
        return "It hangs."


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    problems = []
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        handoff, counting = Path(folder) / "handoff", Path(folder) / "counting"
        subprocess.run([here / "build.py", "Example.Handoff", "handoff", handoff], check=True)
        made = executable(numbers(COUNTING, ["all"])[0])
        if made is None:
            raise SystemExit("The program that counts does not compile.")
        counting.write_bytes(made)
        counting.chmod(0o755)
        for path, meant in (handoff, (0, b"From thread two\n", b"")), (counting, (1, b"", b"")):
            for got, times in Counter(pool.map(run, [path] * runs)).items():
                if got != meant:
                    problems.append(f"{path.name} ends with {got}, {times} times of {runs}")
        read, write = os.pipe()
        os.close(read)
        got = subprocess.run([handoff], stdout=write, timeout=60).returncode
        os.close(write)
        if got != -signal.SIGPIPE:
            problems.append(f"With nobody to read, handoff ends with {got}")
    print(f"2 programs with threads, {runs} runs of each, {len(problems)} differ")
    for problem in problems:
        print(problem)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
