#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""stage0.py --unproved CRATES OUTPUT: compiles crates to an arm64 executable for macOS, with AnTT and clang.

The front end's steps are those of ../../reference/stage0/stage0.sh, whose README.md says what is in CRATES and what
the variables mean. Here a path in CRATES may be quoted, for its spaces. Then `backend/` writes C instead of x86, for the items that the program reaches, and clang
compiles that with `runtime/`. A run with the same WORK as an earlier one keeps each step that nothing has changed.
"""

import ctypes
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REFERENCE = ROOT / "reference"
ANTT = os.environ.get("ANTT") or str(ROOT.parent / "antt/target/release/antt")
JOBS = int(os.environ.get("JOBS", "8"))
JOB_MEMORY = int(os.environ.get("JOB_MEMORY", "4"))
BATCH = int(os.environ.get("BATCH", "120"))
LIMITS = ["--step-limit", "400000000000", "--memory-limit", "256GiB"]
SEPARATOR = "\n====\n"


def say(text):
    print(text, file=sys.stderr, flush=True)


def fail(text):
    raise SystemExit(f"error: {text}")


def listed(terms):
    return "".join(f"{term} ∷ " for term in terms) + "[]"


def texts(words):
    return "".join(f'text "{word}" ∷ ' for word in words) + "[]"


# ---- Running AnTT


class OutOfRoom(Exception):
    pass


LIBPROC = ctypes.CDLL("/usr/lib/libproc.dylib")


def footprint(pid):
    """The bytes that a process holds, with what macOS has compressed. AnTT watches its own on Linux alone."""
    usage = (ctypes.c_uint64 * 64)()
    return usage[9] if LIBPROC.proc_pid_rusage(pid, 0, ctypes.byref(usage)) == 0 else 0


def run(command, out, gibibytes=None):
    """Runs a command with its output in a file. One that takes more memory than that is ended."""
    log = Path(f"{out}.log")
    with open(out, "wb") as to, open(log, "wb") as errors:
        process = subprocess.Popen(command, stdout=to, stderr=errors)
        try:
            while True:
                try:
                    status = process.wait(0.25)
                    break
                except subprocess.TimeoutExpired:
                    if gibibytes and footprint(process.pid) > gibibytes << 30:
                        raise OutOfRoom(out)
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()
    if status == 3:
        raise OutOfRoom(f"{out}: {log.read_text()}")
    if status:
        fail(f"{' '.join(map(str, command))}\n{log.read_text()}")


def each(function, calls, gibibytes=None):
    """Calls a function on each, side by side. One that needs more memory is called again, among fewer."""
    jobs, room, again = JOBS, gibibytes or JOB_MEMORY, []
    calls = list(calls)

    def attempt(call):
        try:
            function(call, room if jobs > 1 else None)
        except OutOfRoom:
            if jobs == 1:
                raise
            again.append(call)

    while calls:
        with ThreadPoolExecutor(jobs) as pool:
            for _ in pool.map(attempt, calls):
                pass
        calls, again = again, []
        jobs, room = max(1, jobs // 2), room * 2


def sources(*folders):
    return [file for folder in folders for file in sorted(folder.rglob("*.antt"))]


class Project:
    """A folder of modules, each with one `value`, which steps evaluate for later ones to import."""

    def __init__(self, folder):
        self.folder, self.lock = folder, threading.Lock()
        self.front = (REFERENCE / "stage0/imports").read_text()
        self.back = (HERE.parent / "imports").read_text() + "from RattleApple.Emit use emit\n"
        (folder / "src").mkdir(parents=True, exist_ok=True)
        given = json.loads((REFERENCE / "antt-project.json").read_text())
        mounts = {name: str((REFERENCE / path).resolve()) for name, path in given["mounts"].items()}
        for name in ("link", "linux", "object"):
            mounts[f"Rattle.{name}"] = str(ROOT / "build/mounts" / name)
        mounts["RattleMini"] = str(HERE.parent / "backend")
        mounts["RattleReference"] = str(REFERENCE)
        mounts["RattleStage0"] = str(REFERENCE / "stage0")
        mounts["RattleApple"] = str(HERE / "backend")
        given.update(name="Build", mounts=mounts)
        (folder / "antt-project.json").write_text(json.dumps(given, indent=2))
        self.library = folder / "src/Lib.antt"
        self.library.touch()
        self.modules = set(self.library.read_text().split("\n"))
        self.keys = {}  # of each module, a hash of all that its value comes from
        front = hashlib.sha256(Path(ANTT).read_bytes() if os.path.isfile(ANTT) else b"")
        for file in sources(REFERENCE, ROOT / "logic"):
            front.update(file.read_bytes())
        back = front.copy()
        for file in sources(HERE.parent / "backend", HERE / "backend", ROOT / "build/mounts"):
            back.update(file.read_bytes())
        self.bases = {self.front: front, self.back: back}

    def path(self, name):
        return self.folder / name

    def module(self, name):
        return self.folder / f"src/{name}.antt"

    def key(self, kind, term, modules, imports=None):
        key = self.bases[imports or self.front].copy()
        key.update("\n".join([kind, term, *(f"{it} {self.keys[it]}" for it in modules)]).encode())
        return key.hexdigest()

    def define(self, name, kind, term, modules=(), imports=None):
        uses = "".join(f"from Build.{it} use value as {it}\n" for it in modules)
        self.keys[name] = self.key(kind, term, modules, imports)
        text = f"{imports or self.front}{uses}abbrev pub value : {kind}\nvalue = {term.replace(chr(10), '')}\n"
        module, new = self.module(name), self.path(f"{name}.new")
        if not module.exists() or module.read_text() != text:
            new.write_text(text)
            new.rename(module)
        with self.lock:
            if f"pub mod {name}" not in self.modules:
                self.modules.add(f"pub mod {name}")
                with open(self.library, "a") as library:
                    library.write(f"pub mod {name}\n")

    def evaluate(self, name, kind, term, modules=(), imports=None, gibibytes=None):
        """The value of a term, as text. It is kept until something that it comes from changes."""
        done, key, kept = self.path(name), self.key(kind, term, modules, imports), self.path(f"{name}.key")
        if not (done.exists() and kept.exists() and kept.read_text() == key):
            done.unlink(missing_ok=True)
            self.define(f"Step{name}", kind, term, modules, imports)
            out = self.path(f"{name}.out")
            run([ANTT, "nf", "--whole", *LIMITS, self.module(f"Step{name}"), "value"], out, gibibytes)
            text = out.read_text()
            failures = re.match(r"record \{failures = [^[][^;]*", text)
            if failures:
                fail(f"{name}: {failures[0]}")
            out.rename(done)
            kept.write_text(key)
        return done.read_text()

    def step(self, name, kind, term, modules=(), gibibytes=None):
        """Evaluates a term once, for later steps to use."""
        value = self.evaluate(name, kind, term, modules, gibibytes=gibibytes)
        value = re.sub(r" \{s = [^{}]*\}", "", value)
        self.define(name, kind, with_strings(value) if kind in ("Parsed", "Part", "Named") else value, modules)


SPELLED = {str(code): chr(code) for code in range(32, 127)}
SPELLED.update({"10": "\\n", "34": '\\"', "92": "\\\\"})


def with_strings(text):
    """Writes "104 ∷ 105 ∷" as 'text "hi" ++', which antt checks and loads several times faster."""
    out, run_of, held, last = [], [], None, ""
    for token in text.split(" "):
        if held is not None:
            if token == "∷":
                run_of.append(SPELLED[held])
                held, last = None, token
                continue
            if run_of:
                out.append(f'text "{"".join(run_of)}" ++ ')
                run_of = []
            out.append(held + " ")
            held = None
        word = token.lstrip("(")
        starts = len(token) - len(word)
        spells = word in SPELLED and (starts or last in ("∷", "="))
        if run_of and (starts or not spells):
            out.append(f'text "{"".join(run_of)}" ++ ')
            run_of = []
        if spells:
            out.append("(" * starts)
            held = word
        else:
            out.append(token + " ")
        last = token
    if held is not None:
        out.append(held)
    return "".join(out)


# ---- The front end


def read_crates(manifest):
    for line in manifest.read_text().splitlines():
        if line.split():
            name, root, *dependencies = shlex.split(line)
            yield name, (manifest.parent / root).absolute(), dependencies


def pieces(root):
    """A crate's files, each with its module's path. A huge line is cut between constants."""
    files = sorted(root.parent.rglob("*.rt"), key=lambda it: bytes(it.relative_to(root.parent)))
    for file in files:
        module = [] if file == root else str(file.relative_to(root.parent))[: -len(".rt")].split("/")
        piece = []
        for line in file.read_bytes().splitlines(keepends=False):
            while len(line) > 40000 and b"; pub const " in line:
                at = line.index(b"; pub const ") + 1
                yield module, b"".join(it + b"\n" for it in [*piece, line[:at]])
                piece, line = [], line[at + 1 :]
            piece.append(line)
        yield module, b"".join(it + b"\n" for it in piece)


def bytes_term(data):
    rows = (", ".join(map(str, data[at : at + 64])) for at in range(0, len(data), 64))
    return "joined [ " + " ".join(f"[ {row} ]," for row in rows) + " ]"


def front_end(project, crates):
    # Syntax, in batches of a crate's files.
    batches, all_pieces = {}, {}
    for name, root, _ in crates:
        if not root.is_file():
            fail(f"there is no file {root}")
        batch, size, found = 100, 0, list(pieces(root))
        all_pieces[name] = found
        for module, data in found:
            if size >= 30000:
                batch, size = batch + 1, 0
            size += len(data)
            batches.setdefault(f"Syntax{batch}_{name}", []).append((module, data))

    def parse(name, gibibytes):
        sources = " ".join(f"({texts(module)}, {bytes_term(data)})," for module, data in batches[name])
        project.step(name, "Parsed", f"parse_pieces [ {sources} ]", gibibytes=gibibytes)
        run([ANTT, "check", "--step-limit", "400000000000", project.module(name)], project.path(f"{name}.checked"), gibibytes)

    say(f"syntax: {len(batches)} batches")
    each(parse, batches)

    # Names, a crate at a time.
    limits = f"(record {{ max_type_depth = {os.environ.get('MAX_TYPE_DEPTH', 'DEFAULT_TYPE_DEPTH')} }})"
    effort = (
        f"(record {{ search_depth = {os.environ.get('SEARCH_DEPTH', 'DEFAULT_SEARCH_DEPTH')};"
        f" max_macro_depth = {os.environ.get('MAX_MACRO_DEPTH', 'DEFAULT_MACRO_DEPTH')} }})"
    )
    every, items, named = "(λ _. no_item)", f"(no_items {limits} {effort})", []
    for name, _, dependencies in crates:
        say(f"names: {name}")
        syntax, parts = sorted(it for it in batches if it.split("_", 1)[1] == name), []
        crate = (
            f'{items} (record {{ name = text "{name}"; dependencies = {texts(dependencies)}; files = [] }})'
            f" (files_of ({listed(syntax)}))"
        )
        # Expanding all of a crate's own macros in one process may take too much memory.
        if any(b"macro_rules!" in data for _, data in all_pieces[name]):
            while True:
                part = f"Part{len(parts) + 1}_{name}"
                project.step(part, "Part", f"read_part 600 {crate} ({listed(parts)})", [*syntax, *parts, *named])
                parts.append(part)
                if project.path(part).read_text().startswith("record {failures = []; unread = none"):
                    break
        if sum(len(data) for _, data in all_pieces[name]) < 400000:
            project.step(f"Crate_{name}", "Named", f"name_crate {crate} ({listed(parts)})", [*syntax, *parts, *named])
        else:
            imported = f"Imported_{name}"
            project.step(imported, "Named", f"import_crate {crate} ({listed(parts)})", [*syntax, *parts, *named])
            project.step(f"Crate_{name}", "Named", f"finish_crate {items} {imported}", [imported, *named])
        named.append(f"Crate_{name}")
        every = f"(then_named {every} Crate_{name})"
        items = f"(items_of {every} Crate_{name})"
    project.define("Every", "Items", items, named)

    # MIR, in batches of items.
    ends = project.evaluate("Ends", "List ℕ", f"batch_ends {os.environ.get('SOURCE_BYTES', '6000')} Every", ["Every"])
    cuts = [0, *map(int, re.findall(r"\d+", ends))]
    say(f"MIR: {len(cuts) - 1} batches")

    # A process pays for each module that it imports, so a batch gets only the crates below its own.
    below, starts = {}, {}
    for name, _, dependencies in crates:
        wanted = {named[0], f"Crate_{name}"}.union(*(below[it] for it in dependencies))
        below[name], every = [it for it in named if it in wanted], "(λ _. no_item)"
        for crate in below[name]:
            every = f"(then_named {every} {crate})"
        project.define(f"Seen_{name}", "Items", f"items_of {every} Crate_{name}", below[name])
        first = re.match(r"[^=]*= \[\]; count = (\d+)", project.path(f"Crate_{name}").read_text()[:200])
        if first:
            starts[int(first[1])] = name

    translations = []
    for low, high in zip(cuts, cuts[1:]):
        name = starts.get(low, translations[-1][2] if translations else None)
        translations.append((low, high, name))

    def translate(batch, gibibytes):
        low, high, name = batch
        project.step(f"Mir{low}", "Translated", f"translate_batch Seen_{name} {low} {high}", [f"Seen_{name}"], gibibytes)

    each(translate, translations)

    skipped = []
    for low, _, _ in translations:
        for group in re.findall(r"skipped = ([^\[][^;]*)", project.module(f"Mir{low}").read_text()):
            for item, rest in re.findall(r"\((\d+),(.*?)(?=\(\d+,|$)", group, re.S):
                path = "".join(chr(int(it)) for it in re.findall(r"\b\d+\b", rest.split("[],")[0]))
                reason = re.search(r'"([^"]*)"', rest)
                skipped.append(f"skipped {item} {path}: {reason[1] if reason else 'out of fuel'}")
    project.path("skipped").write_text("".join(f"{it}\n" for it in skipped))
    if skipped:
        say(f"{len(skipped)} items of the source are skipped; {project.path('skipped')} lists them")

    # A binary search for the batch that has the item `id`.
    def search(low, high):
        middle = (low + high) // 2
        if low == middle:
            return f"Mir{cuts[middle]}"
        return f"(elim (id < {cuts[middle]}) [ true ↦ {search(low, middle)} | false ↦ {search(middle, high)} ])"

    project.step("BuiltIn", "List (List ℕ × ℕ)", "built_in_traits Every", ["Every"])
    project.step("Definers", "List (ℕ × ℕ)", "definers Every", ["Every"])
    main = project.evaluate("Main", "ℕ", "main_id Every", ["Every"]).strip()
    mir = [f"Mir{low}" for low in cuts[:-1]]
    project.define(
        "Whole", "Source", f"program_of {limits} BuiltIn Definers {main} (λ id. {search(0, len(cuts) - 1)})",
        ["BuiltIn", "Definers", *mir],
    )  # fmt: skip


# ---- The backend. Each round asks for the items that the last one's texts name.

NAMED = re.compile(r"\{\{([a-z]+_item [^{}]*)\}\}")  # a brace of C's may come just before
STRING = re.compile(r'"((?:[^"\\]|\\.)*)"', re.S)
ESCAPE = re.compile(r"\\(?:u\{([0-9a-fA-F]+)\}|(.))", re.S)
ESCAPED = {"n": "\n", "t": "\t", "r": "\r", "0": "\0"}
INPUTS = "static_item 2001"  # the bounds of the arguments and variables, which `runtime.c` has


def joined(text):
    """The text that a normal `List String` spells."""
    if STRING.sub("", text).strip(" \n∷()[]"):
        fail(f"the backend's text has no value: {STRING.sub('', text)[:300]}")
    whole = "".join(STRING.findall(text))
    return ESCAPE.sub(lambda it: chr(int(it[1], 16)) if it[1] else ESCAPED.get(it[2], it[2]), whole)


def emit_all(project):
    first = project.evaluate("First", "List String", "first_need Whole", ["Whole"], project.back)
    main = re.search(r"function_item .*?(?=[;\"]|$)", joined(first))[0].strip()
    texts_of, wanted = {}, [main]

    while wanted:
        say(f"backend: {len(wanted)} items")
        size = max(20, min(BATCH, -(-len(wanted) // JOBS)))
        batches = []
        for at in range(0, len(wanted), size):
            batch = wanted[at : at + size]
            batches.append(batch)

        def emit(batch, gibibytes):
            name = "Emit" + hashlib.sha256("\n".join(batch).encode()).hexdigest()[:16]
            term = f"emit Whole [ {', '.join(batch)} ]"
            try:
                text = project.evaluate(name, "List String", term, ["Whole"], project.back, gibibytes)
            except OutOfRoom as error:
                # AnTT can print only so long a list.
                if len(batch) == 1 or "too deep to print" not in str(error):
                    raise
                half = len(batch) // 2
                emit(batch[:half], gibibytes)
                emit(batch[half:], gibibytes)
                return
            found = joined(text).split(SEPARATOR)
            if len(found) != len(batch) + 1 or found[-1]:
                fail(f"{name} has {len(found) - 1} texts for {len(batch)} items")
            texts_of.update(zip(batch, found))

        each(emit, batches)
        needs = {it for batch in batches for item in batch for it in NAMED.findall(texts_of[item])}
        wanted = sorted(needs - texts_of.keys() - {INPUTS})
    missing = [item for item, text in texts_of.items() if text.startswith("missing")]
    if missing:
        fail("the program needs, and has no MIR or layout for, " + "; ".join(missing))
    return main, texts_of


# ---- C


def processor():
    """This Mac's processor, as clang's `-mcpu`, which `native` gives too old a name if clang is older than the Mac."""
    if os.environ.get("CPU"):
        return os.environ["CPU"]
    brand = subprocess.run(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout
    chip = re.match(r"Apple (M\d+)", brand)
    name = f"apple-{chip[1].lower()}" if chip else "native"
    test = ["/usr/bin/clang", f"-mcpu={name}", "-x", "c", "-fsyntax-only", "/dev/null"]
    return name if subprocess.run(test, capture_output=True).returncode == 0 else "native"


FRAME = re.compile(r"\$(\d+)\$")


def symbol(item):
    if item == INPUTS:
        return "rattle_inputs"
    kind, rest = item.split(" ", 1)
    number = re.search(r"\d+", rest)
    return f"{kind[: -len('_item')]}{number[0] if number else ''}_{hashlib.sha256(item.encode()).hexdigest()[:12]}"


def frame(end, limit, homes):
    """Declares an array for each home, so that clang can keep it in registers, and one for what comes and goes.

    A place is given by how far it is below the frame's top, which stands at a multiple of 16.
    """
    declared, places = ["_Alignas(16) char nothing[16];"], []
    for depth, size in homes:
        if size:
            before = -depth % 16
            declared.append(f"_Alignas(16) char h{depth}[{(before + max(size, 8) + 15) // 16 * 16}];")
            places.append((depth, size, f"h{depth}", before))
    if limit > end:
        top = (limit + 15) // 16 * 16
        declared.append(f"_Alignas(16) char rest[{top - end // 16 * 16}];")
        places.append((limit, limit - end, "rest", top - limit))
    by_depth = {}

    def place(found):
        depth = int(found[1])
        if depth not in by_depth:
            holds = (it for it in places if it[0] - it[1] < depth <= it[0])
            top, _, array, before = next(holds, (depth, 0, "nothing", 0))
            by_depth[depth] = f"({array}+{before + top - depth})"
        return by_depth[depth]

    return "".join(declared), place


def in_c(text):
    return NAMED.sub(lambda it: symbol(it[1]), text)


def function_text(item, text):
    header, _, body = text.partition("\n")
    kind, *numbers = header.split()
    parameters = int(numbers[0])
    signature = f"W {symbol(item)}({', '.join(f'W a{i}' for i in range(parameters))}{', ' if parameters else ''}W r)"
    if kind == "stub":
        return signature, f"{signature} {{ rattle_overflow(); }}\n"
    homes = [tuple(map(int, it.split(":"))) for it in numbers[3:]]
    declared, place = frame(int(numbers[1]), int(numbers[2]), homes)
    return signature, f"{signature} {{\n{declared}\n{in_c(FRAME.sub(place, body))}}}\n"


def data_text(item, text):
    """A constant or variable, as a struct of its bytes and pointers. It goes by its symbol, whose type is another."""
    header, *chunks = text.strip("\n").split("\n")
    kind, *numbers = header.split()
    name = symbol(item)
    if kind == "local":
        size, align = max(int(numbers[0]), 1), int(numbers[1])
        return f'_Thread_local _Alignas({max(align, 16)}) char at_{name}[{size}] __asm("_{name}");\n'
    fields, values = [], []
    for index, chunk in enumerate(chunks):
        what, first, rest = (chunk.split(" ", 2) + ["", ""])[:3]
        if what == "bytes" and int(first):
            fields.append(f"unsigned char f{index}[{first}];")
            values.append(f".f{index}={{{rest}}}")
        elif what == "zeros" and int(first):
            fields.append(f"unsigned char f{index}[{first}];")
        elif what == "pointer":
            fields.append(f"W f{index};")
            values.append(f".f{index}=(W)((char*){in_c(rest)}+{first})")
        elif what not in ("bytes", "zeros"):
            fail(f"{item} has the chunk {chunk[:80]}")
    if not fields:
        fields.append("char none;")
    constant = "const " if kind == "constant" else ""
    return (
        f"{constant}struct __attribute__((packed, aligned({max(int(numbers[0]), 16)}))) {{{' '.join(fields)}}}"
        f' at_{name} __asm("_{name}") = {{{",".join(values)}}};\n'
    )


def build(project, main, texts_of, output):
    folder = project.path("c")
    folder.mkdir(exist_ok=True)
    for old in folder.iterdir():
        old.unlink()
    functions, data, declared = [], [], []
    for item, text in texts_of.items():
        if item.startswith("function_item "):
            signature, body = function_text(item, text)
            declared.append(f"{signature};\n")
            functions.append(body)
        else:
            local = "_Thread_local " if text.startswith("local") else ""
            declared.append(f"extern {local}char {symbol(item)}[];\n")
            data.append(data_text(item, text))
    calls = sorted(set(re.findall(r"\bsys_\w+(?=\()", "".join(functions))))
    known = set(re.findall(r"^W (sys_\w+)\(", (HERE / "runtime/runtime.c").read_text(), re.M))
    unknown = [it for it in calls if it not in known]
    if unknown:
        say("these system calls fail with ENOSYS: " + " ".join(it[4:] for it in unknown))
    (folder / "program.h").write_text(
        '#include "rattle.h"\nextern char rattle_inputs[];\n'
        + "".join(f"W {it}();\n" for it in calls) + "".join(declared)
    )  # fmt: skip
    files, part, size = [], [], 0
    for body in [*functions, None]:
        if body is None or size > 3_000_000:
            files.append(folder / f"code{len(files)}.c")
            files[-1].write_text('#include "program.h"\n' + "".join(part))
            part, size = [], 0
        if body is not None:
            part.append(body)
            size += len(body)
    files.append(folder / "data.c")
    # A `main` that gives a struct, as an `ExitCode` is, writes it to its last argument.
    files[-1].write_text(
        '#include "program.h"\n' + "".join(data) + "".join(f"W {it}() {{ return -38ull; }}\n" for it in unknown)
        + f"W rattle_main(void) {{ _Alignas(16) char out[64] = {{0}}; W it = {symbol(main)}((W)out); return it | L8(out); }}\n"
    )  # fmt: skip
    files.append(HERE / "runtime/runtime.c")
    cpu = processor()
    stubs = sum(text.startswith("stub") for text in texts_of.values())
    say(f"clang: {len(functions)} functions, {len(data)} constants and variables, {len(files)} files, for {cpu}")
    if stubs:
        listed_in = project.path("stubs")
        listed_in.write_text("".join(f"{it}\n" for it, text in texts_of.items() if text.startswith("stub")))
        say(f"{stubs} functions aren't compiled, and overflow if they are called; {listed_in} lists them")
    flags = [
        "-std=gnu17", "-O2", f"-mcpu={cpu}", "-w", "-fno-strict-aliasing", "-fwrapv", "-ffp-contract=off",
        "-fno-delete-null-pointer-checks", "-ftrivial-auto-var-init=zero", "-fbracket-depth=100000",
        "-fvisibility=hidden", f"-I{HERE / 'runtime'}", f"-I{folder}",
    ]  # fmt: skip

    def compile_one(file, _):
        run(["/usr/bin/clang", *flags, "-c", file, "-o", folder / f"{file.stem}.o"], folder / f"{file.stem}.said")

    each(compile_one, files)
    made = project.path("made")
    run(["/usr/bin/clang", "-Wl,-dead_strip", *(folder / f"{it.stem}.o" for it in files), "-o", made], project.path("link"))
    made.replace(output)


def main():
    if len(sys.argv) != 4 or sys.argv[1] != "--unproved":
        say("usage: stage0.py --unproved CRATES OUTPUT")
        fail("no contract is proved of the MIR, nor anything of this backend, so the first argument has to be --unproved")
    manifest, output = Path(sys.argv[2]).resolve(), Path(sys.argv[3]).absolute()
    if not Path(ANTT).is_file() and not os.environ.get("ANTT"):
        fail("AnTT isn't built. In ../antt, run: cargo build --release --locked")
    sys.setrecursionlimit(100000)
    os.environ["LC_ALL"] = "C"
    os.environ.setdefault("ANTT_CACHE_DIR", str(ROOT / "build/antt-cache"))
    subprocess.run([sys.executable, HERE / "mounts.py"], cwd=ROOT, check=True)
    project = Project(Path(os.environ.get("WORK") or tempfile.mkdtemp(prefix="rattle-")).resolve())
    began = time.time()
    front_end(project, list(read_crates(manifest)))
    main_item, texts_of = emit_all(project)
    build(project, main_item, texts_of, output)
    say(f"wrote {output} in {time.time() - began:.0f} s")


if __name__ == "__main__":
    main()
