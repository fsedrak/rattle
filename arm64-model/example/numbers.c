// SPDX-License-Identifier: Apache-2.0
// Not proved: a program for the tests, which uses the stack, data, recursion and most integer
// instructions. test/programs.sh compares its run on the model with its run on the Mac.
#include "system.h"

enum { LIMIT = 200 };
static uint8_t composite[LIMIT];                     // zeros that are not in the file
static uint64_t seed = 0x123456789ABCDEF, total = 7;  // data that the program changes
static int64_t values[24];

__attribute__((noinline)) static void print(int fd, int64_t n, char after) {
  char text[24];
  char *next = text + sizeof text;
  *--next = after;
  uint64_t left = n < 0 ? -(uint64_t)n : (uint64_t)n;
  do *--next = '0' + left % 10; while (left /= 10);
  if (n < 0) *--next = '-';
  if (sys_write(fd, next, text + sizeof text - next) < 0) sys_exit(1);
}

__attribute__((noinline)) static uint64_t ways(uint32_t n, uint32_t k) {
  return k == 0 || k == n ? 1 : ways(n - 1, k - 1) + ways(n - 1, k);
}

static uint64_t random64(void) {
  seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
  return seed;
}

__attribute__((noinline)) static void sort(int64_t *a, int n) {
  for (int i = 1; i < n; i++)
    for (int j = i; j > 0 && a[j - 1] > a[j]; j--) {
      int64_t t = a[j];
      a[j] = a[j - 1], a[j - 1] = t;
    }
}

int main(void) {
  for (int i = 2; i < LIMIT; i++) {
    if (composite[i]) continue;
    print(1, i, ' ');
    total += i;
    for (int j = i * i; j < LIMIT; j += i) composite[j] = 1;
  }
  print(1, total, '\n');
  for (uint32_t k = 0; k <= 9; k++) print(1, ways(9, k), k < 9 ? ' ' : '\n');
  for (int i = 0; i < 24; i++) values[i] = (int64_t)random64() >> (random64() % 64);
  sort(values, 24);
  for (int i = 0; i < 24; i++) print(1, values[i], '\n');
  print(1, __builtin_popcountll(seed) * 100 + __builtin_clzll(seed >> 9), '\n');
  __int128 wide = (__int128)values[0] * values[23];
  print(2, (int64_t)(wide >> 64), '\n');
  print(2, (int64_t)wide / -12345, '\n');
  if (sys_write(17, "x", 1) != -1) sys_exit(1);  // not open
  sys_exit(total % 256);
}
