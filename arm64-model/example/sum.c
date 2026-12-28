// SPDX-License-Identifier: Apache-2.0
#include <stdint.h>
#include <stdio.h>

// Example/Sum.lean proves the machine code that clang makes of this function.
__attribute__((noinline)) uint64_t sum(const uint64_t *a, uint64_t n) {
  uint64_t total = 0;
  for (uint64_t i = 0; i < n; i++) total += a[i];
  return total;
}

int main(void) {
  uint64_t a[] = {3, 5, 7, 11};
  printf("%llu\n", sum(a, 4));
  return 0;
}
