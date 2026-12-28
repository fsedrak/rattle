#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Writes the bytes of an executable as a Lean definition, or with --antt as one of AnTT.
usage: embed.py EXECUTABLE NAME [--antt]"""
import sys
data = open(sys.argv[1], "rb").read()
digits = "%x" % int.from_bytes(data, "little")
if sys.argv[3:] == ["--antt"]:
    print(f"""-- SPDX-License-Identifier: Apache-2.0
-- The bytes of the executable `{sys.argv[2]}`, last byte first. `../../../test/example.sh` makes this file.
from Arm64.MacOS.MachO use File, File-ofNat

unfoldable pub {sys.argv[2]}File : File
{sys.argv[2]}File =
    File-ofNat {len(data)}
      0x{digits}""")
    sys.exit()
print(f"""-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.MacOS.MachO

/-! The bytes of the executable `{sys.argv[2]}`, last byte first. `test/example.sh` makes this file. -/

@[expose] public section
namespace Arm64.Example

def {sys.argv[2]}File : MacOS.File := .ofNat {len(data)} 0x{digits}

end Arm64.Example""")
