// SPDX-License-Identifier: Apache-2.0
// Runs each case that `arm64-check gen` wrote as one instruction on this processor, and writes the
// state that it leaves. Signals do the work: a case starts by returning from a handler with its
// registers, and ends at a BRK or a fault, whose handler sees every register. macOS on arm64 only.
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <unistd.h>

enum { SLOT = 16, MARGIN = 64, PAGE = 16384, WINDOW = 256 };  // words, slots, bytes, bytes
#define CODE 0x10000000000ull
#define DATA 0x20000000000ull
#define BRK 0xD4200000u

struct input {
  uint64_t word, x[32], flags;
  __uint128_t v[32];
  uint8_t mem[WINDOW];
  uint64_t pad[2];
};
struct output {
  uint64_t x[32], pc, flags, signal, dirty;
  __uint128_t v[32];
  uint8_t mem[WINDOW];
};

static struct input *in;
static struct output *out;
static size_t count, at;
static uint8_t *data, *window;
static uint8_t zeros[PAGE];
static sigjmp_buf finished;

static uint64_t pc_of(size_t i) { return CODE + 4 * (SLOT * (MARGIN + i) + 4); }

static void begin(ucontext_t *u) {
  struct input *c = &in[at];
  _STRUCT_ARM_THREAD_STATE64 *s = &u->uc_mcontext->__ss;
  memcpy(s->__x, c->x, sizeof s->__x);
  s->__fp = c->x[29];
  s->__lr = c->x[30];
  s->__sp = c->x[31];
  s->__pc = pc_of(at);
  s->__cpsr = (s->__cpsr & 0x0FFFF3FF) | (uint32_t)(c->flags << 28);  // BTYPE is clear
  memcpy(u->uc_mcontext->__ns.__v, c->v, sizeof c->v);
  memcpy(window, c->mem, WINDOW);
}

static void handler(int signal, siginfo_t *info, void *context) {
  ucontext_t *u = context;
  if (at < count) {
    struct output *r = &out[at];
    _STRUCT_ARM_THREAD_STATE64 *s = &u->uc_mcontext->__ss;
    memcpy(r->x, s->__x, sizeof s->__x);
    r->x[29] = s->__fp;
    r->x[30] = s->__lr;
    r->x[31] = s->__sp;
    r->pc = s->__pc;
    r->flags = s->__cpsr >> 28;
    r->signal = signal;
    memcpy(r->v, u->uc_mcontext->__ns.__v, sizeof r->v);
    memcpy(r->mem, window, WINDOW);
    r->dirty = memcmp(data, zeros, PAGE - WINDOW) != 0;
    if (r->dirty) memset(data, 0, PAGE - WINDOW);
    at++;
  } else at = 0;  // the first signal only starts the cases
  if (at == count) siglongjmp(finished, 1);
  begin(u);
}

static void *map(uint64_t where, size_t size, int prot, int flags) {
  void *p = mmap((void *)where, size, prot, MAP_PRIVATE | MAP_ANON | flags, -1, 0);
  if ((uint64_t)p != where) { fprintf(stderr, "cannot map %llx\n", where); exit(2); }
  return p;
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: run cases results\n"); return 2; }
  FILE *f = fopen(argv[1], "rb");
  if (!f) { perror(argv[1]); return 2; }
  fseek(f, 0, SEEK_END);
  count = ftell(f) / sizeof *in;
  rewind(f);
  in = malloc(count * sizeof *in);
  out = calloc(count, sizeof *out);
  if (!count || fread(in, sizeof *in, count, f) != count) { fprintf(stderr, "bad cases\n"); return 2; }
  fclose(f);

  size_t words = SLOT * (count + 2 * MARGIN), bytes = (4 * words + PAGE - 1) / PAGE * PAGE;
  uint32_t *code = map(CODE, bytes, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_JIT);
  data = map(DATA, PAGE, PROT_READ | PROT_WRITE, 0);
  window = data + PAGE - WINDOW;
  pthread_jit_write_protect_np(0);
  for (size_t i = 0; i < bytes / 4; i++) code[i] = BRK;
  for (size_t i = 0; i < count; i++) {
    uint32_t *slot = code + SLOT * (MARGIN + i);
    slot[4] = (uint32_t)in[i].word;
    memcpy(slot + 8, in[i].mem, 32);  // for loads relative to PC
  }
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(code, bytes);

  stack_t stack = { .ss_size = 1 << 17 };
  stack.ss_sp = malloc(stack.ss_size);
  sigaltstack(&stack, 0);
  struct sigaction a = { .sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK };
  sigfillset(&a.sa_mask);
  int signals[] = { SIGTRAP, SIGSEGV, SIGBUS, SIGILL };
  for (int i = 0; i < 4; i++) sigaction(signals[i], &a, 0);
  alarm(120);  // a case that loops ends the run
  at = count;
  if (!sigsetjmp(finished, 1)) __builtin_debugtrap();

  f = fopen(argv[2], "wb");
  if (!f || fwrite(out, sizeof *out, count, f) != count || fclose(f)) { perror(argv[2]); return 2; }
  return 0;
}
