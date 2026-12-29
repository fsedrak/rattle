#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes antt/Arm64/Unfold.antt, which lists the definitions that proofs evaluate."""
import os, re
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../antt/Arm64")
bits = """BitVec.toNat BitVec.ofNat BitVec.ofInt BitVec.allOnes BitVec.add BitVec.sub BitVec.mul
  BitVec.udiv BitVec.neg BitVec.◌&&&◌ BitVec.◌|||◌ BitVec.◌^^^◌ BitVec.~~~◌ BitVec.◌<<<◌
  BitVec.◌>>>◌ BitVec.append BitVec.getLsbD BitVec.toInt BitVec.sshiftRight BitVec.setWidth
  BitVec.signExtend""".split()
base = """ofBool allOnes bit msb toInt ofInt ult ule slt sle sshiftRight zext sext slice field lane
  ofList ofLanes""".split()
names = ["X86.Std." + n for n in bits] + ["X86.Base.Bits." + n for n in base]
for module in ["State", "Bitmask", "Prog", "Encode", "Decode", "Float", "Exec", "Machine", "MacOS/MachO", "MacOS/Calls",
               "MacOS/Process", "Compare"]:
    path = os.path.join(root, module + ".antt")
    if os.path.exists(path):
        for name in re.findall(r"^unfoldable pub (\S+)", open(path).read(), re.M):
            names.append("Arm64." + module.replace("/", ".") + "." + name)
with open(os.path.join(root, "Unfold.antt"), "w") as out:
    out.write("""-- SPDX-License-Identifier: Apache-2.0
-- `unfolding Arm64.Unfold.all` evaluates the model. `../../test/unfold.py` makes this file.
unfoldable pub all : Unit {0}
unfolding
""" + "".join(f"  {n}\n" for n in names) + "all = tt\n")
