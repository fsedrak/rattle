#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes the bytes of an executable as a Lean definition. usage: embed.py EXECUTABLE NAME"""
import sys
data = open(sys.argv[1], "rb").read()
digits = "%x" % int.from_bytes(data, "little")
print(f"""-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.MachO

/-! The bytes of the executable `{sys.argv[2]}`, last byte first. `test/example.sh` makes this file. -/

@[expose] public section
namespace Arm64.Example

def {sys.argv[2]}File : MacOS.File := .ofNat {len(data)} 0x{digits}

end Arm64.Example""")
