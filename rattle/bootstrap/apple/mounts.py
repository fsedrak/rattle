# SPDX-License-Identifier: Apache-2.0
"""Writes build/mounts, as ../mounts/generate.sh does, without bash 4 or the GNU tools.

That folder lets plain AnTT load the specs that the bootstrap backend imports. The rules are generate.sh's, and
../mounts/README.md explains them. Types still come from ../mounts/types.awk.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path("bootstrap/mounts")
CALL_TABLE_LOCK = Path("logic/linux/table/model.lock")
MODEL_LOCK = Path("compiler/backend/refinement/model/source/model.lock")


def header_and_body(text):
    """Splits off a license header, which the locks' sums leave out."""
    lines = text.splitlines(keepends=True)
    header, end = "", 0
    for index, line in enumerate(lines):
        bare = line.rstrip("\n")
        if (index == 0 and not bare.startswith("-- Copyright ")) or not re.fullmatch(r"--( [^\r]*)?", bare):
            break
        header += line
        if re.match(r"-- (SPDX-License-Identifier: |Modified by )", bare):
            end = index + 1
    return "".join(lines[:end]), "".join(lines[end:])


def locked_files(lock, model):
    """The files of the model of x86 that a lock lists, each checked against its sum."""
    for line in lock.read_text().splitlines():
        expected, name = line.split()
        header, body = header_and_body((model / name).read_text())
        if hashlib.sha256(body.encode()).hexdigest() != expected:
            raise SystemExit(f"error: {name} in the model of x86 differs from {lock}")
        yield name, header, body


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def write_model(out, model):
    headers = ""
    for name, header, body in locked_files(MODEL_LOCK, model):
        parts = name.split("/")
        to = "/".join([parts[0], *parts[3:]])
        headers += f"{to}:\n{header}\n"
        write(out / to, body)
    write(out / "HEADERS", headers)


def write_call_table(out, model):
    headers, modules, src = "", [], out / "src"
    for name, header, body in locked_files(CALL_TABLE_LOCK, model):
        module = name.split("/", 3)[3]
        modules.append(module)
        headers += f"{module}:\n{header}\n"
        write(src / module, re.sub(r"\bX86(User)?\.([A-Z])", r"RattleCallTable.\2", body))
    for module in modules:
        parent = src
        for part in module[: -len(".antt")].split("/"):
            if not Path(f"{parent}.antt").exists():
                lib = parent / "Lib.antt"
                old = lib.read_text() if lib.exists() else ""
                if f"pub mod {part}" not in old.splitlines():
                    lib.write_text(old + f"pub mod {part}\n")
            parent = parent / part
    write(out / "HEADERS", headers)


def same_tree(a, b):
    def listing(root):
        found = {}
        for folder, folders, files in os.walk(root):
            for name in folders + files:
                path = Path(folder, name)
                if path.is_symlink():
                    found[str(path.relative_to(root))] = os.readlink(path)
                elif path.is_file():
                    found[str(path.relative_to(root))] = path.read_bytes()
        return found
    return b.is_dir() and listing(a) == listing(b)


def replace(new, old):
    """An unchanged folder stays as it is, since another AnTT may be reading it."""
    if same_tree(new, old):
        shutil.rmtree(new)
    else:
        shutil.rmtree(old, ignore_errors=True)
        new.rename(old)


# ---- Types and constants


def constants(prefix, path, known):
    """A file's unsigned constants. Later ones may name earlier ones, of any file of the crate."""
    text = ""
    for line in Path(path).read_text().splitlines():
        line = re.sub(r" as [a-z0-9]+", "", line)
        line = line.replace("u32::MAX", "((1<<32)-1)", 1).replace("i32::MAX", "((1<<31)-1)", 1)
        line = line.replace("i64::MAX", "((1<<62)-1+(1<<62))", 1)
        while True:
            shorter = re.sub(r"\b((0x)?[0-9a-f]+)_([0-9a-f])", r"\1\3", line)
            if shorter == line:
                break
            line = shorter
        found = re.fullmatch(r"(?:pub )?const ([A-Z0-9_]+): u[a-z0-9]+ = (.*);", line)
        if not found:
            continue
        name, value = found.groups()
        if not re.fullmatch(r"[A-Za-z0-9_ ()<*/+-]+", value):
            raise SystemExit(f"error: {path}: can't compute {name}")
        known[name] = eval(value.replace("/", "//"), {"__builtins__": {}}, known)
        text += f"\nabbrev pub {prefix}{name} : ℕ\n{prefix}{name} = {known[name]}\n"
    return text


def prefix_of(file):
    path = file.removeprefix("src/") if hasattr(str, "removeprefix") else re.sub(r"^src/", "", file)
    return "" if path == "lib.rt" else path[: -len(".rt")].replace("/", "-") + "-"


class Mounts:
    def __init__(self, out):
        self.out, self.new = out, Path(f"{out}.new")
        self.folder, self.sources, self.seen, self.library = {}, [], {}, {}
        for line in (HERE / "sources").read_text().splitlines():
            crate, kind, rest = line.split(" ", 2)
            if kind == "folder":
                self.folder[crate] = rest
            else:
                self.sources.append((crate, kind, *rest.split(" ", 1)))
        for root in ("logic", "compiler", "antt/lib", "antt/port"):
            for folder, folders, files in os.walk(root, followlinks=True):
                folders[:] = [it for it in folders if it != "tests"]
                if "antt-project.json" in files:
                    name = json.loads(Path(folder, "antt-project.json").read_text())["name"]
                    self.library[name] = folder

    def types(self, crate):
        stand_in = HERE / "stand-ins" / crate / "types.antt"
        written = stand_in.read_text().splitlines() if stand_in.exists() else []
        is_import = re.compile(r"(from|use) ")
        text = "from Prim.Native.Nat use ℕ\nfrom RattleIntegers.Integer use ℤ\nfrom std.Bool use Bool\nfrom std.List use List\n"
        text += "".join(line + "\n" for line in written if is_import.match(line))
        given = ""
        for own, kind, file, *names in self.sources:
            if own == crate and kind == "types":
                given += f"#file {prefix_of(file)}. {names[0]}\n" + Path(self.folder[crate], file).read_text()
        text += subprocess.run(["awk", "-f", HERE / "types.awk"], input=given, text=True, check=True,
                               stdout=subprocess.PIPE, env={**os.environ, "LC_ALL": "en_US.UTF-8"}).stdout
        text += "".join(line + "\n" for line in written if not is_import.match(line))
        known = {}
        constants("", "compiler/limits/src/lib.rt", known)
        for own, kind, file, *_ in self.sources:
            if own == crate and kind == "constants":
                text += constants(prefix_of(file), Path(self.folder[crate], file), known)
        return text

    def locate(self, crate, path):
        own = Path(self.folder[crate])
        choices = [HERE / "stand-ins" / crate / "specs" / f"{path}.antt", own / "specs" / f"{path}.antt"]
        if path.startswith("Lemmas/"):
            choices.append(own / "lemmas" / f"{path[len('Lemmas/'):]}.antt")
        return next((it for it in choices if it.is_file()), None)

    def add(self, crate, parts):
        """Adds the module that this path ends in, and all that it uses."""
        waiting = [(crate, parts)]
        while waiting:
            crate, parts = waiting.pop()
            if crate not in self.folder:
                raise SystemExit(f"error: {crate} has no folder in {HERE}/sources")
            path, file = "", None
            for part in parts:
                further = f"{path}/{part}" if path else part
                found = self.locate(crate, further)
                if not found:
                    break
                path, file = further, found
            if not file or (crate, path) in self.seen:
                continue
            self.seen[crate, path] = file
            text = file.read_text()
            for used in set(re.findall(r"\bRattle\.([a-z0-9_]+\.specs[.A-Za-z0-9]*)", text)):
                own, rest = used.split(".specs", 1)
                waiting.append((own, [it for it in rest.split(".") if it]))
            for child in re.findall(r"^(?:pub )?mod (\w+)(?: +--.*)?$", text, re.M):
                waiting.append((crate, [*path.split("/"), child]))

    def write_modules(self):
        declared = {}
        for (crate, path), file in self.seen.items():
            src, path = self.new / crate / "src", f"specs/{path}"
            link = src / f"{path}.antt"
            link.parent.mkdir(parents=True, exist_ok=True)
            final = self.out / crate / "src" / f"{path}.antt"
            link.symlink_to(os.path.relpath(file.resolve(), final.parent.absolute()))
            while "/" in path:
                parent, last = path.rsplit("/", 1)
                if (crate, parent[len("specs/"):]) not in self.seen:
                    declared.setdefault(src / f"{parent}.antt", set()).add(f"pub mod {last}\n")
                path = parent
        for file, lines in declared.items():
            write(file, "".join(sorted(lines)))

    def write_project(self, crate):
        src = self.new / crate / "src"
        used = set()
        for folder, _, files in os.walk(src):
            for file in files:
                text = Path(folder, file).read_text()
                used.update(f"Rattle.{it}" for it in re.findall(r"\bRattle\.([a-z0-9_]+)\.", text))
                used.update(re.findall(
                    r"\b(Rattle[A-Za-z0-9]+|X86|X86User|std|native|text|reals|mathlib|seplogic)\.[A-Z]", text))
        mounts = {f"Rattle.{crate}": "."}
        for name in sorted(used):
            if name.startswith("Rattle."):
                mounts.setdefault(name, f"../{name[len('Rattle.'):]}")
            elif name in self.library:
                mounts[name] = f"../../../{self.library[name]}"
        project = {"name": f"Mounted_{crate}", "mounts": mounts, "native-extensions": ["nat", "char", "string"]}
        write(self.new / crate / "antt-project.json", json.dumps(project, indent=2) + "\n")
        return project

    def generate(self):
        shutil.rmtree(self.new, ignore_errors=True)
        for line in (HERE / "modules").read_text().splitlines():
            if line and not line.startswith("#"):
                crate, *parts = line.split(".")
                self.add(crate, parts)
        self.write_modules()
        with_types = {it[0] for it in self.sources}
        projects = {}
        for crate in self.folder:
            src = self.new / crate / "src"
            src.mkdir(parents=True, exist_ok=True)
            if crate in with_types:
                write(src / "types.antt", self.types(crate))
            names = sorted(it.stem for it in src.glob("*.antt"))
            write(src / "Lib.antt", "".join(f"pub mod {it}\n" for it in names))
            projects[crate] = self.write_project(crate)
        self.write_listing(projects["runtime"])
        replace(self.new, self.out)

    def write_listing(self, runtime):
        """The runtime's routines, as data."""
        src = self.new / "listing/src"
        src.mkdir(parents=True)
        (src / "Listing.antt").symlink_to(f"../../../../{HERE}/listing/Listing.antt")
        for module in ("Inputs", "Launch", "Routines", "Vdso"):
            text = Path(self.folder["runtime"], "specs", f"{module}.antt").read_text()
            text = re.sub(r"Rattle\.assembler\.specs\.Assembler\b", "RattleListing.Listing", text)
            write(src / f"{module}.antt", text.replace("Rattle.runtime.specs.", "RattleListing."))
        write(src / "Lib.antt", "".join(f"pub mod {it}\n" for it in ("Inputs", "Launch", "Listing", "Routines", "Vdso")))
        mounts = {k: v for k, v in runtime["mounts"].items() if k != "Rattle.runtime"}
        mounts = {("RattleListing" if v == "." else k): v for k, v in mounts.items()}
        mounts.setdefault("RattleListing", ".")
        write(self.new / "listing/antt-project.json", json.dumps({**runtime, "name": "RattleListing", "mounts": mounts}, indent=2) + "\n")


def generate(model=Path("../x86-model")):
    build = Path("build")
    build.mkdir(exist_ok=True)
    for name, writer in (("x86-model", write_model), ("call-table", write_call_table)):
        new = build / f"{name}.new"
        shutil.rmtree(new, ignore_errors=True)
        writer(new, model)
        replace(new, build / name)
    Mounts(build / "mounts").generate()


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parents[2])
    generate()
