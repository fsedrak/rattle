// SPDX-License-Identifier: Apache-2.0
// The model lets threads take turns, one instruction at a time. For ordered instructions that is an
// assumption about the processor. This looks for an outcome that no turns can give:
//
//   store buffering   both threads write their own word and then read the other's, and both read the old value
//   message passing   a thread sees the flag, but not the data that was written before it
//   independent reads two readers see two writes in different orders
//
//   clang -O2 -o litmus litmus.c && ./litmus [rounds]
//
// Plain instructions are there to show that the test would notice: for them such outcomes are allowed.
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long word;
#define BATCH 256
// Each word has a cache line of its own.
static struct { word x, a[15], y, b[15]; } cell[BATCH];
static word seen[4][BATCH];
static atomic_ulong ready, done;
static int kind;

static inline void put(word *p, word v, int how) {
  word old = 0;
  if (how == 0) asm volatile("str %1, %0" : "=m"(*p) : "r"(v));
  if (how == 1) asm volatile("stlr %1, [%0]" :: "r"(p), "r"(v) : "memory");
  if (how == 2) asm volatile("swpal %2, %0, [%1]" : "=r"(old) : "r"(p), "r"(v) : "memory");
  if (how == 3) asm volatile("ldaddal %2, %0, [%1]" : "=r"(old) : "r"(p), "r"(v) : "memory");
  if (how == 4) asm volatile("casal %0, %2, [%1]" : "+r"(old) : "r"(p), "r"(v) : "memory");
}
static inline word get(word *p, int how) {
  word v;
  if (how == 0) asm volatile("ldr %0, %1" : "=r"(v) : "m"(*p));
  else asm volatile("ldar %0, [%1]" : "=r"(v) : "r"(p) : "memory");
  return v;
}

static int how;
static void part(int me, int i) {
  word *x = &cell[i].x, *y = &cell[i].y;
  if (kind == 0 && me < 2) { put(me ? y : x, 1, how); seen[me][i] = get(me ? x : y, how); }
  if (kind == 1 && me == 0) { put(x, 1, 0); put(y, 1, how); }  // the data is plain
  if (kind == 1 && me == 1) { seen[0][i] = get(y, how); seen[1][i] = get(x, 0); }
  if (kind == 2 && me < 2) put(me ? y : x, 1, how);
  if (kind == 2 && me == 2) { seen[0][i] = get(x, how); seen[1][i] = get(y, how); }
  if (kind == 2 && me == 3) { seen[2][i] = get(y, how); seen[3][i] = get(x, how); }
}
static int threads, rounds;
static void *run(void *arg) {
  int me = (int)(long)arg;
  for (word r = 1; r <= (word)rounds; r++) {
    while (atomic_load(&ready) < r) {}
    for (volatile int k = rand_r(&(unsigned){r * 7 + me}) % 64; k > 0; k--) {}
    for (int i = 0; i < BATCH; i++) part(me, i);
    atomic_fetch_add(&done, 1);
  }
  return 0;
}
int main(int count, char **given) {
  rounds = count > 1 ? atoi(given[1]) : 20000;
  static const char *kinds[] = {"store buffering", "message passing", "independent reads"};
  static const char *ways[] = {"plain", "STLR", "SWPAL", "LDADDAL", "CASAL"};
  int bad = 0;
  for (kind = 0; kind < 3; kind++) for (how = 0; how < 5; how++) {
    threads = kind == 2 ? 4 : 2;
    ready = done = 0;
    pthread_t t[4];
    for (long i = 0; i < threads; i++) pthread_create(&t[i], 0, run, (void *)i);
    word odd = 0;
    for (word r = 1; r <= (word)rounds; r++) {
      for (int i = 0; i < BATCH; i++) cell[i].x = cell[i].y = 0;
      atomic_store(&done, 0);
      atomic_store(&ready, r);
      while (atomic_load(&done) < (word)threads) {}
      for (int i = 0; i < BATCH; i++)
        odd += kind == 0 ? !seen[0][i] && !seen[1][i] : kind == 1 ? seen[0][i] && !seen[1][i]
             : seen[0][i] && !seen[1][i] && seen[2][i] && !seen[3][i];
    }
    for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
    printf("%-18s %-8s %lu of %lu\n", kinds[kind], ways[how], odd, (word)rounds * BATCH);
    if (how) bad += odd != 0;
  }
  return bad != 0;
}
