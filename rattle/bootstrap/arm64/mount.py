#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes ../../build/arm64-model: the AnTT version of ../../../arm64-model, over Rattle's copy of X86.

AnTT wants one library of each name, and Rattle has its own copy of the x86 model. The files are links."""
import json
import os
import shutil
from pathlib import Path

here = Path(__file__).resolve().parent
rattle = here.parent.parent
source = rattle.parent / "arm64-model/antt/Arm64"
out = rattle / "build/arm64-model"
shutil.rmtree(out, ignore_errors=True)
for file in sorted(source.rglob("*.antt")):
    link = out / "src" / file.relative_to(source)
    link.parent.mkdir(parents=True, exist_ok=True)
    link.symlink_to(os.path.relpath(file, link.parent))
(out / "antt-project.json").write_text(json.dumps({
    "name": "Arm64",
    "mounts": {
        "RattleIeee": "../../logic/semantics/ieee",
        "RattleIntegers": "../../logic/semantics/integers",
        "X86": "../../compiler/backend/refinement/model/source/x86",
        "native": "../../antt/lib/native",
        "std": "../../antt/lib",
    },
    "native-extensions": ["nat"],
}, indent=2) + "\n")
