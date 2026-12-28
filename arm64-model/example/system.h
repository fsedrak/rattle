// SPDX-License-Identifier: Apache-2.0
// The two system calls of macOS that the model has. Apple promises no stable numbers, so ordinary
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
