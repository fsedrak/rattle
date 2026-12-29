// SPDX-License-Identifier: Apache-2.0
// The system calls of macOS that the model has. Apple promises no stable numbers, so ordinary
// programs should call libSystem instead.
#include <stddef.h>
#include <stdint.h>

// Returns -1 on an error.
static inline long sys_write(int fd, const void *from, size_t bytes) {
  register long x0 __asm__("x0") = fd;
  register const void *x1 __asm__("x1") = from;
  register size_t x2 __asm__("x2") = bytes;
  register long x16 __asm__("x16") = 4;
  __asm__ volatile("svc #0x80\n\tcsinv x0, x0, xzr, cc"
                   : "+r"(x0), "+r"(x1) : "r"(x2), "r"(x16) : "cc", "memory");
  return x0;
}

__attribute__((noreturn)) static inline void sys_exit(int status) {
  register long x0 __asm__("x0") = status;
  register long x16 __asm__("x16") = 1;
  __asm__ volatile("svc #0x80" : : "r"(x0), "r"(x16) : "memory");
  __builtin_unreachable();
}

// Those of lean/Arm64/MacOS/Calls.lean. Returns minus the error's number on an error.
static inline long sys_call(long number, long a, long b, long c, long d, long e) {
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  register long x3 __asm__("x3") = d;
  register long x4 __asm__("x4") = e;
  register long x16 __asm__("x16") = number;
  __asm__ volatile("svc #0x80\n\tcsneg x0, x0, x0, cc"
                   : "+r"(x0), "+r"(x1) : "r"(x2), "r"(x3), "r"(x4), "r"(x16) : "cc", "memory");
  return x0;
}

enum { READ = 3, CLOSE = 6, PREAD = 153, PWRITE = 154, LSEEK = 199, FSTAT = 339, OPENAT = 463, FSTATAT = 470,
       UNLINKAT = 472, RENAMEAT = 488, HERE = -2 };
