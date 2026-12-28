// SPDX-License-Identifier: Apache-2.0
// Checks on this Mac what lean/Arm64/MacOS/Process.lean says that a call of write leaves in the
// registers: only X0, X1, X18 and the flags may change, C tells of an error, and X0 is the count or
// the error. Each call is one SVC between two signals, whose handler sees every register.
#include <errno.h>
#include <fcntl.h>
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <unistd.h>

struct regs { uint64_t x[32], pc; uint32_t flags; __uint128_t v[32]; };
static struct regs before, after;
static uint32_t *code;
static volatile int stage;
static struct regs home;

static void get(ucontext_t *u, struct regs *r) {
  _STRUCT_ARM_THREAD_STATE64 *s = &u->uc_mcontext->__ss;
  memcpy(r->x, s->__x, sizeof s->__x);
  r->x[29] = s->__fp, r->x[30] = s->__lr, r->x[31] = s->__sp, r->pc = s->__pc;
  r->flags = s->__cpsr;
  memcpy(r->v, u->uc_mcontext->__ns.__v, sizeof r->v);
}

static void put(ucontext_t *u, const struct regs *r) {
  _STRUCT_ARM_THREAD_STATE64 *s = &u->uc_mcontext->__ss;
  memcpy(s->__x, r->x, sizeof s->__x);
  s->__fp = r->x[29], s->__lr = r->x[30], s->__sp = r->x[31], s->__pc = r->pc;
  s->__cpsr = r->flags;
  memcpy(u->uc_mcontext->__ns.__v, r->v, sizeof r->v);
}

// The first BRK is in `call`. It goes to the SVC, whose BRK comes back.
static void handler(int signal, siginfo_t *info, void *context) {
  if (stage++ == 0) {
    get(context, &home);
    before.flags = (home.flags & 0x0FFFFFFF) | (before.flags & 0xF0000000);
    put(context, &before);
  } else {
    get(context, &after);
    home.pc += 4;
    put(context, &home);
  }
}

static uint64_t random64(void) { return (uint64_t)arc4random() << 32 | arc4random(); }

int main(int argc, char **argv) {
  int calls = argc > 1 ? atoi(argv[1]) : 100000;
  code = mmap(0, 16384, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
  uint8_t *data = mmap(0, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (code == MAP_FAILED || data == MAP_FAILED) { perror("mmap"); return 2; }
  pthread_jit_write_protect_np(0);
  code[0] = 0xD4001001, code[1] = 0xD4200000;
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(code, 8);
  stack_t stack = { .ss_size = 1 << 17 };
  stack.ss_sp = malloc(stack.ss_size);
  sigaltstack(&stack, 0);
  struct sigaction a = { .sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK };
  sigaction(SIGTRAP, &a, 0);
  sigaction(SIGSEGV, &a, 0);
  sigaction(SIGBUS, &a, 0);
  signal(SIGPIPE, SIG_IGN);

  int null = open("/dev/null", O_WRONLY), ends[2], broken[2];
  char path[] = "/tmp/arm64-syscalls-XXXXXX";
  int file = mkstemp(path);
  unlink(path);
  if (pipe(ends) || pipe(broken) || null < 0 || file < 0) { perror("setup"); return 2; }
  close(broken[0]);
  fcntl(ends[0], F_SETFL, O_NONBLOCK);  // it may be empty when it is drained
  fcntl(ends[1], F_SETFL, O_NONBLOCK);
  int targets[] = { null, file, ends[1], broken[1], 9999, -1 };
  int bad = 0, errors = 0, partial = 0, x1 = 0, x18 = 0, nzv = 0;
  for (int i = 0; i < calls && bad < 10; i++) {
    for (int r = 0; r < 31; r++) before.x[r] = random64();
    for (int r = 0; r < 32; r++) before.v[r] = (__uint128_t)random64() << 64 | random64();
    int fd = targets[arc4random_uniform(6)];
    size_t offset = arc4random_uniform(4096), bytes = arc4random_uniform(4) ? arc4random_uniform(60000) : 0;
    for (int k = 0; k < 64; k++) data[offset + k] = random64();
    before.x[0] = (random64() << 32) | (uint32_t)fd;  // the high half does not matter
    before.x[1] = (uint64_t)(data + offset);
    before.x[2] = bytes;
    before.x[16] = 4;
    before.x[31] = (uint64_t)data + 65536 - 16 * arc4random_uniform(100);
    before.pc = (uint64_t)code;
    before.flags = (uint32_t)random64();
    if (fd == file) { lseek(file, 0, SEEK_SET); ftruncate(file, 0); }
    if (fd == ends[1] && arc4random_uniform(3) == 0) {
      static char drain[65536];
      (void)!read(ends[0], drain, 1 + arc4random_uniform(sizeof drain));
    }
    stage = 0;
    __builtin_debugtrap();
    int error = after.flags >> 29 & 1;
#define CHECK(ok, ...) \
  do { if (!(ok)) { bad++; printf("call %d: ", i); printf(__VA_ARGS__); puts(""); } } while (0)
    CHECK(stage == 2 && after.pc == before.pc + 4, "PC is %llx", after.pc);
    for (int r = 2; r < 32; r++)
      if (r != 18) CHECK(after.x[r] == before.x[r], "X%d changed", r);
    CHECK(!memcmp(after.v, before.v, sizeof after.v), "a vector register changed");
    if (error) CHECK(after.x[0] != 0 && after.x[0] < 4096, "error %llu", after.x[0]);
    else CHECK(after.x[0] <= bytes, "wrote %llu of %zu bytes", after.x[0], bytes);
    if (!error && fd == file) {
      static uint8_t back[65536];
      ssize_t got = pread(file, back, sizeof back, 0);
      CHECK(got == (ssize_t)after.x[0] && !memcmp(back, data + offset, got), "other bytes in the file");
    }
    errors += error;
    partial += !error && after.x[0] < bytes;
    x1 += after.x[1] != before.x[1];
    x18 += after.x[18] != before.x[18];
    nzv += ((after.flags ^ before.flags) & 0xD0000000) != 0;
  }
  printf("%d calls, %d errors, %d partial: %d differ (X1 changed in %d, X18 in %d, N, Z or V in %d)\n",
         calls, errors, partial, bad, x1, x18, nzv);
  return bad != 0;
}
