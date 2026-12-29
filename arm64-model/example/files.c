// SPDX-License-Identifier: Apache-2.0
// Not proved: a program for the tests, which uses its arguments and variables and every system call of the
// model. It makes two files in the folder that it runs in, and removes them. test/programs.sh compares its run
// on the model with its run on the Mac.
#include "system.h"

static uint8_t buffer[700];
static struct { uint32_t before[2]; uint8_t rest[136]; } status;  // struct stat, 144 bytes

static size_t length(const char *text) {
  size_t n = 0;
  while (text[n]) n++;
  return n;
}

__attribute__((noinline)) static void say(const char *text) {
  if (sys_write(1, text, length(text)) < 0) sys_exit(90);
}

__attribute__((noinline)) static void number(const char *what, long n) {
  char text[24], *next = text + sizeof text;
  uint64_t left = n < 0 ? -(uint64_t)n : (uint64_t)n;
  *--next = 0, *--next = '\n';
  do *--next = '0' + left % 10; while (left /= 10);
  if (n < 0) *--next = '-';
  say(what), say(" "), say(next);
}

static long size_of(void) { return *(long *)(status.rest + 88); }

__attribute__((noinline)) static long show(const char *path) {
  long file = sys_call(OPENAT, HERE, (long)path, 0, 0, 0), all = 0;
  if (file < 0) return file;
  for (;;) {
    long size = sys_call(READ, file, (long)buffer, sizeof buffer, 0, 0);
    if (size < 0) return size;
    if (!size) break;
    all += size;
    if (sys_write(1, buffer, size) != size) sys_exit(91);
  }
  number("fstat", sys_call(FSTAT, file, (long)&status, 0, 0, 0));
  if (size_of() != all && (all || size_of())) number("another size", size_of());
  number("close", sys_call(CLOSE, file, 0, 0, 0, 0));
  return all;
}

int main(int argc, char **argv, char **envp) {
  number("arguments", argc);
  for (int i = 1; i < argc; i++) say(argv[i]), number(":", show(argv[i]));
  long variables = 0, letters = 0;
  for (char **it = envp; *it; it++) variables++, letters += length(*it);
  number("variables", variables), number("letters", letters);

  // O_RDWR | O_CREAT | O_EXCL
  long file = sys_call(OPENAT, HERE, (long)"arm64-files.tmp", 0xA02, 0600, 0);
  if (file < 0) number("openat", file), sys_exit(92);
  number("again", sys_call(OPENAT, HERE, (long)"arm64-files.tmp", 0xA02, 0600, 0));
  number("write", sys_write(file, "0123456789", 10));
  number("pwrite", sys_call(PWRITE, file, (long)"abc", 3, 12, 0));
  number("lseek", sys_call(LSEEK, file, -4, 1, 0, 0));
  number("read", sys_call(READ, file, (long)buffer, 20, 0, 0));
  buffer[4] = '.', buffer[9] = 0;
  say((char *)buffer), say("\n");
  number("pread", sys_call(PREAD, file, (long)buffer, 5, 1, 0));
  buffer[5] = 0;
  say((char *)buffer), say("\n");
  number("lseek", sys_call(LSEEK, file, 7, 9, 0, 0));  // no such origin
  number("rename", sys_call(RENAMEAT, HERE, (long)"arm64-files.tmp", HERE, (long)"arm64-other.tmp", 4));
  number("fstatat", sys_call(FSTATAT, HERE, (long)"arm64-files.tmp", (long)&status, 0, 0));
  number("fstatat", sys_call(FSTATAT, HERE, (long)"arm64-other.tmp", (long)&status, 0, 0));
  number("size", size_of());
  number("unlink", sys_call(UNLINKAT, HERE, (long)"arm64-other.tmp", 0, 0, 0));
  number("unlink", sys_call(UNLINKAT, HERE, (long)"arm64-other.tmp", 0, 0, 0));
  number("close", sys_call(CLOSE, file, 0, 0, 0, 0));
  number("close", sys_call(CLOSE, file, 0, 0, 0, 0));
  number("read", sys_call(READ, file, (long)buffer, 5, 0, 0));
  number("input", sys_call(READ, 0, (long)buffer, 5, 0, 0));
  if (sys_write(1, buffer, 5) != 5) sys_exit(93);
  sys_exit(argc + 40);
}
