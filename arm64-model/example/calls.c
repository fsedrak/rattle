// SPDX-License-Identifier: Apache-2.0
// Not proved: every system call of the model in a few instructions, whatever it answers. test/antt.sh runs it
// with made-up answers on both versions of the model.
#include "system.h"

static uint8_t room[200];
static const char path[] = "calls.tmp";

int main(int argc, char **argv) {
  long file = sys_call(OPENAT, HERE, (long)argv[0], 0, 0, 0);
  long size = sys_call(READ, file, (long)room, 100, 0, 0);
  sys_call(PREAD, file, (long)room + 50, size & 63, 7, 0);
  sys_call(PWRITE, file, (long)room, room[1] & 63, 3, 0);
  sys_call(LSEEK, file, -size, 1, 0, 0);
  sys_call(FSTAT, file, (long)room, 0, 0, 0);
  sys_call(FSTATAT, HERE, (long)path, (long)room + 8, 0, 0);
  sys_call(RENAMEAT, HERE, (long)path, HERE, (long)argv[argc - 1], 4);
  sys_call(UNLINKAT, HERE, (long)path, 0, 0, 0);
  sys_call(CLOSE, file, 0, 0, 0, 0);
  sys_write(1, room, size & 63);
  sys_exit(room[size & 63]);
}
