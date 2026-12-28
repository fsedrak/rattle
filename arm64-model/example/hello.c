// SPDX-License-Identifier: Apache-2.0
#include "system.h"

// lean/Example/Hello.lean proves the file that clang makes of this program.
static const char text[] = "Hello from a proved arm64 program!\n";

int main(void) {
  const char *next = text;
  size_t left = sizeof text - 1;
  while (left) {
    long done = sys_write(1, next, left);
    if (done <= 0) sys_exit(1);
    next += done;
    left -= done;
  }
  sys_exit(0);
}
