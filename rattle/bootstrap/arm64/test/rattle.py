#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""rattle.py [NAME...]: compiles Rattle's test programs one by one with ../compile.py, and runs them on this Mac.

They are those of ../../apple/tests.py, in one crate, so the front end runs once. The build is kept in WORK, which is
build/arm64-tests if it isn't set. It takes an hour the first time.
"""

import os
import re
import signal
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
WORK = Path(os.environ.setdefault("WORK", str(ROOT / "build/arm64-tests"))).resolve()
sys.path[:0] = [str(HERE.parent), str(HERE.parent.parent / "apple")]
import compile as arm64  # noqa: E402
import stage0  # noqa: E402
import tests  # noqa: E402

# These use something that `../front/` doesn't translate, and should end with SIGTRAP when they reach it.
LEFT_OUT = {
    "files": "files",
    "threads": "threads",
    **dict.fromkeys(
        ["fraction_arithmetic", "grades", "lunar_lander", "machine", "matrix_product", "meter_ring_buffer", "shape_report"]
        + ["shapes", "weekly_timesheet", "word_frequency"],
        "floating-point numbers",
    ),
}


def main():
    found = list(tests.cases())
    tests.write_sources(found)
    arm64.prepare()
    project = arm64.Project(WORK / "steps")
    stage0.front_end(project, list(stage0.read_crates(WORK / "crates")))
    first = arm64.first_item(project)
    lines = arm64.survey(project, "Whole", ["Whole"], [first])
    # The crate's main reads a byte, and then calls the main of one of the programs. They are named in this order,
    # among others that have type arguments.
    wrapper = re.search(r"(?m)^needs (function_item .*)$", "\n".join(lines[first]))[1]
    plain = re.findall(r"(?m)^needs (function_item \(callee \d+ C\.no_args\))$", "\n".join(lines[wrapper]))
    mains = plain[1:]
    if len(mains) != len(found):
        stage0.fail(f"the tests' main calls {len(mains)} programs, and there are {len(found)}")
    chosen = [n for n, it in enumerate(found) if not sys.argv[1:] or any(name in it[0] for name in sys.argv[1:])]
    (WORK / "programs").mkdir(exist_ok=True)
    refused, left = {}, {}

    def build(n, gibibytes):
        try:
            left[n] = arm64.compile_program(project, WORK / f"programs/case{n}", mains[n], lines, name=f"Case{n}", gibibytes=gibibytes)
        except SystemExit as error:
            refused[n] = str(error)

    stage0.each(build, chosen)
    passed, failures, wrapped, stopped = 0, 0, [], []
    for n in chosen:
        name, _, expected, status = found[n]
        text, returned = "", refused.get(n)
        if returned is None:
            try:
                done = subprocess.run([WORK / f"programs/case{n}"], stdin=subprocess.DEVNULL, capture_output=True, timeout=60, cwd=WORK)
                text, returned = done.stdout.decode(errors="replace"), done.returncode
            except subprocess.TimeoutExpired:
                returned = "nothing in 60 s"
        so_far = "".join(expected.split()).startswith("".join(text.split()))
        if status is None:
            text += f"returns {returned}"
        same = "".join(text.split()) == "".join(expected.split()) and (status is None or returned == status)
        short = name.split("/")[-1]
        if short in LEFT_OUT and returned == -signal.SIGTRAP and left.get(n) and so_far:
            stopped.append(short)
        elif same and short not in LEFT_OUT:
            passed += 1
        elif short in tests.WRAPS and returned == 0:
            wrapped.append(name)
        else:
            failures += 1
            print(f"{n} {name}: status {returned}\n  has      {text[:300]!r}\n  expected {expected[:300]!r}\n  left out {left.get(n)}")
    print(f"{passed} of {len(chosen)} programs pass, and {failures} fail")
    for name in stopped:
        print(f"stops where it should: {name}, which needs {LEFT_OUT[name]}")
    for name in wrapped:
        print(f"also wrong: {name}, which goes on after an overflow, a known fault of the reference")
    return failures > 0


if __name__ == "__main__":
    sys.exit(main())
