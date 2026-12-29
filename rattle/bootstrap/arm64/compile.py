#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""compile.py --unproved CRATES OUTPUT: compiles Rattle crates to a macOS executable with the proved arm64 backend.

The front end is ../../reference, as for ../apple/stage0.py, whose README.md says what CRATES and the variables are. Then
`front/` turns its MIR into a program of the backend's language. What is proved is about that program: the executable does
what it means. That it means what the source does is not proved, so --unproved is required."""
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "apple")]
import stage0  # noqa: E402
from build import executable  # noqa: E402

FRONT = HERE / "front"
MODEL = HERE.parent.parent.parent / "arm64-model/antt"
IMPORTS = """from RattleArm64.Quick use quick_pieces
from RattleArm64Front.Emit use emit, rows
from RattleArm64Front.Link use linked
"""


class Project(stage0.Project):
    """The steps of a build, with the arm64 backend for what comes after MIR"""

    def __init__(self, folder):
        super().__init__(folder)
        file = folder / "antt-project.json"
        given = json.loads(file.read_text())
        given["mounts"].update(RattleArm64=str(HERE), RattleArm64Front=str(FRONT))
        file.write_text(json.dumps(given, indent=2))
        self.last = (HERE.parent / "imports").read_text() + IMPORTS
        base = self.bases[self.back].copy()
        for module in stage0.sources(HERE / "src", FRONT, MODEL):
            base.update(module.read_bytes())
        self.bases[self.last] = base


def needs(text):
    return {it[len("needs ") :] for it in text if it.startswith("needs ")}


def survey(project, source, modules, starts):
    """The lines of `Emit.antt` for these items and each that they need."""
    lines, wanted = {}, list(starts)
    while wanted:
        stage0.say(f"backend: {len(wanted)} items")
        size = max(20, min(stage0.BATCH, -(-len(wanted) // stage0.JOBS)))
        batches = [wanted[at : at + size] for at in range(0, len(wanted), size)]

        def one(batch, gibibytes):
            name = "Arm" + stage0.hashlib.sha256("\n".join(batch).encode()).hexdigest()[:16]
            term = f"emit {source} [ {', '.join(batch)} ]"
            text = stage0.joined(project.evaluate(name, "List String", term, modules, project.last, gibibytes))
            found = text.split("\n\n")
            if len(found) != len(batch) + 1 or found[-1]:
                stage0.fail(f"{name} has {len(found) - 1} texts for {len(batch)} items")
            lines.update((item, it.strip("\n").split("\n")) for item, it in zip(batch, found))

        stage0.each(one, batches)
        wanted = sorted({it for batch in batches for item in batch for it in needs(lines[item])} - lines.keys())
    return lines


def needed_by(main, lines):
    """What a program needs of what `survey` found"""
    found, wanted = {}, [main]
    while wanted:
        item = wanted.pop()
        if item not in found:
            found[item] = lines[item]
            wanted += needs(lines[item])
    return {item: found[item] for item in sorted(found)}


def tree(entries):
    """`Entries` of `RattleMini.Linker.Directory`, from (hash, item, number) in order"""
    if not entries:
        return "no_entries"
    middle = len(entries) // 2
    key, item, number = entries[middle]
    return f"(entry {tree(entries[:middle])} {key} (at ({item}) {number}) {tree(entries[middle + 1 :])})"


def hints(main, lines):
    of_kind = {kind: [it for it, text in lines.items() if text[0].split()[0] == kind] for kind in ("function", "filled", "empty")}
    calls = [int(it.split()[1]) for text in lines.values() for it in text if it.startswith("calls ")]
    most = max(calls, default=0)
    # The backend's own functions come first, and then one for each number of arguments: `caller_number (suc most)`
    numbers = [(it, 11 + most + 1 + n) for n, it in enumerate(of_kind["function"])]
    numbers += [(it, n) for n, it in enumerate(of_kind["filled"] + of_kind["empty"])]
    entries = sorted((int(lines[it][0].split()[1]), it, n) for it, n in numbers)
    if len({it[0] for it in entries}) != len(entries):
        stage0.fail("two items have the same hash")
    fields = {"main": main, "most_arguments": most, "numbers": tree(entries)}
    fields |= {("functions" if kind == "function" else kind): f"[ {', '.join(its)} ]" if its else "[]" for kind, its in of_kind.items()}
    return "(record { " + "; ".join(f"{name} = {it}" for name, it in fields.items()) + " })"


def first_item(project, source="Whole", modules=("Whole",)):
    """The function that runs `main`"""
    text = stage0.joined(project.evaluate("ArmFirst", "List String", f"first_need {source}", modules, project.last))
    return re.search(r"function_item .*?(?=[;\"]|$)", text)[0].strip()


def compile_program(project, output, main, lines, source="Whole", modules=("Whole",), name="Program", gibibytes=None):
    """Writes the executable of a function that takes nothing. Returns the functions with statements left out."""
    lines = needed_by(main, lines)
    missing = [item for item, it in lines.items() if it[0] == "missing"]
    if missing:
        stage0.fail("the program needs, and has no MIR or layout for, " + "; ".join(missing))
    left = [it for it, text in lines.items() if text[0].startswith("function") and text[0].split()[3] != "0"]
    term = f"elim (linked {source} {hints(main, lines)}) [ some it ↦ rows 100000 (quick_pieces it) | none ↦ [] ]"
    found = [int(it) for it in re.findall(r"\d+", project.evaluate(name, "List (List ℕ)", term, modules, project.last, gibibytes))]
    if not found:
        stage0.fail("the parts of the program don't fit together")
    made = executable(found)
    if made is None:
        stage0.fail("the backend refuses the program")
    stage0.say(f"{name}: {sum(it[0].startswith('function') for it in lines.values())} functions, {found[5]} instructions")
    # macOS remembers the signature of a file that it has run, so this is a new one each time.
    Path(output).unlink(missing_ok=True)
    Path(output).write_bytes(made)
    os.chmod(output, 0o755)
    return left


def prepare():
    if not Path(stage0.ANTT).is_file() and not os.environ.get("ANTT"):
        stage0.fail("AnTT isn't built. In ../../../antt, run: cargo build --release --locked")
    sys.setrecursionlimit(100000)
    os.environ["LC_ALL"] = "C"
    os.environ.setdefault("ANTT_CACHE_DIR", str(stage0.ROOT / "build/antt-cache"))
    subprocess.run([sys.executable, HERE.parent / "apple/mounts.py"], cwd=stage0.ROOT, check=True)
    subprocess.run([sys.executable, HERE / "mount.py"], check=True)


def main():
    if len(sys.argv) != 4 or sys.argv[1] != "--unproved":
        raise SystemExit(__doc__)
    manifest, output = Path(sys.argv[2]).resolve(), Path(sys.argv[3]).absolute()
    prepare()
    project = Project(Path(os.environ.get("WORK") or tempfile.mkdtemp(prefix="rattle-")).resolve())
    began = time.time()
    stage0.front_end(project, list(stage0.read_crates(manifest)))
    if project.path("Main").read_text().strip() == "0":
        stage0.fail("the last crate has no `main` that takes nothing and gives a u8 or an ExitCode, as the reference wants")
    first = first_item(project)
    left = compile_program(project, output, first, survey(project, "Whole", ["Whole"], [first]))
    if left:
        stage0.say(f"{len(left)} functions have a statement that isn't compiled. A program that reaches one ends with SIGTRAP:")
        stage0.say("\n".join(left))
    stage0.say(f"wrote {output} in {time.time() - began:.0f} s")


if __name__ == "__main__":
    main()
