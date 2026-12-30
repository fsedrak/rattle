#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tests.py [NAME...]: runs programs/, the reference's test programs and tests/first_programs on this Mac.

They are the modules of one crate, whose main reads which of them to run, as in ../../reference/tests/run.sh. The build
is kept in WORK, which is build/apple-tests if it isn't set. It takes an hour and up to 17 GB of memory the first time.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REFERENCE = ROOT / "reference/tests"
WORK = Path(os.environ.get("WORK") or ROOT / "build/apple-tests").resolve()
CRATES = "core os access heap global alloc std".split()
# The reference's front end refuses these, before any code is written for a processor. Its README lists such gaps.
REFUSED = {
    "bank": "a bound of `dyn Error` is ambiguous",
    "grocery_receipt": "a name isn't found",
    "sequences": "a function returns an `impl Iterator`",
    "todo": "no rule of a macro matches",
    "detaching": "it doesn't know `nanosleep`",
    "notices": "a method isn't found, and it doesn't know `nanosleep`",
}

# What each program is started with. `programs/inputs.rt` prints it.
ARGUMENTS = ["two words", ""]
VARIABLES = {**os.environ, "RATTLE_TEST": "a value"}

# These should end in a panic where an operator overflows. The reference's README says that its code wraps instead.
WRAPS = {"bowling_night", "dungeon_crawl", "meter_ring_buffer"}


def cases():
    """Each program's name, source, and the output and status that it should have."""
    for folder, names in (REFERENCE, "programs/*/*.rt"), (HERE, "programs/*.rt"):
        for file in sorted(folder.glob(names)):
            expected = "".join(re.findall(r"^//= (.*)$", file.read_text(), re.M))
            yield str(file.relative_to(folder.parent).with_suffix("")), file, expected, None
    for file in sorted((ROOT / "tests/first_programs").glob("*/src/main.rt")):
        name = file.parent.parent.name
        if name in REFUSED:
            continue
        # Here a panic ends the program with SIGTRAP.
        panics = "status = PANICKED" in (file.parent.parent / "BUILD.bazel").read_text()
        yield f"first_programs/{name}", file, (file.parent.parent / "expected.txt").read_text(), -signal.SIGTRAP if panics else 0
    # Bazel runs these for x86-64. `orderings` should not compile.
    for file in sorted((ROOT / "tests/library/threads").glob("*.rt")):
        name, output = file.stem, file.with_suffix(".stdout")
        if name == "orderings" or name in REFUSED:
            continue
        if "fn main() -> u8" in file.read_text():
            yield f"threads/{name}", file, "returns 0", None
        else:
            yield f"threads/{name}", file, output.read_text() if output.exists() else "", 0


def write_sources(found):
    folder = WORK / "cases"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    modules, arms = [], []
    for index, (_, file, _, status) in enumerate(found):
        text = file.read_text()
        for helper in re.findall(r"^mod (\w+);", text, re.M):
            (folder / f"case{index}").mkdir(exist_ok=True)
            shutil.copy(REFERENCE / f"helpers/{helper}.rt", folder / f"case{index}/{helper}.rt")
        text = re.sub(r"^fn main", "pub fn main", text, flags=re.M)
        text = re.sub(r"\bcrate::", f"crate::case{index}::", text)
        text = text.replace("pub(crate)", f"pub(in crate::case{index})")
        (folder / f"case{index}.rt").write_text(text)
        modules.append(f"mod case{index};\n")
        arms.append(f"{index} => case{index}::main(),\n" if status is None else f"{index} => {{ let _ = case{index}::main(); 0 }}\n")
    (folder / "main.rt").write_text(
        "".join(modules)
        + "fn main() -> u8 { let mut it = [255u8]; let _ = std::io::read(0, &mut it); match it[0] {\n"
        + "".join(arms) + "_ => 255 } }\n"
    )  # fmt: skip
    crates = [f'{name} "{ROOT}/library/{name}/src/lib.rt" {" ".join(CRATES[:at])}\n' for at, name in enumerate(CRATES)]
    crates.append(f'declared "{REFERENCE}/helpers/declared/lib.rt" std\n')
    crates.append("cases cases/main.rt os std declared\n")
    (WORK / "crates").write_text("".join(crates))


def main():
    found = list(cases())
    write_sources(found)
    build = [sys.executable, HERE / "stage0.py", "--unproved", WORK / "crates", WORK / "program"]
    subprocess.run(build, env={**os.environ, "WORK": str(WORK / "steps")}, check=True)
    tried, failures, wrapped = 0, 0, []
    for index, (name, _, expected, status) in enumerate(found):
        if sys.argv[1:] and not any(it in name for it in sys.argv[1:]):
            continue
        tried += 1
        try:
            done = subprocess.run([WORK / "program", *ARGUMENTS], input=bytes([index]), capture_output=True, timeout=60, cwd=WORK, env=VARIABLES)
            text, returned = done.stdout.decode(errors="replace"), done.returncode
        except subprocess.TimeoutExpired:
            text, returned = "", "nothing in 60 s"
        if status is None:
            text += f"returns {returned}"
        same = "".join(text.split()) == "".join(expected.split())
        if not same and name.split("/")[-1] in WRAPS:
            wrapped.append(name)
        elif not same:
            failures += 1
            print(f"{name}: status {returned}\n  has      {text[:300]!r}\n  expected {expected[:300]!r}")
    print(f"{tried - failures - len(wrapped)} of {tried} programs pass, and {failures} fail")
    for name in wrapped:
        print(f"also wrong: {name}, which goes on after an overflow, a known fault of the reference")
    for name, reason in REFUSED.items():
        print(f"not tried: {name}, since {reason}")
    return failures > 0


if __name__ == "__main__":
    sys.exit(main())
