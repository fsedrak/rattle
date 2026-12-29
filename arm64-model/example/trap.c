// SPDX-License-Identifier: Apache-2.0
// Not proved: prints one text, and then ends with SIGTRAP. test/programs.sh compares its run on the
// model with its run on the Mac.
#include "system.h"

int main(void) {
  static const char text[] = "about to stop\n";
  sys_write(1, text, sizeof text - 1);
  __builtin_trap();
}
