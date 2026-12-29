// SPDX-License-Identifier: Apache-2.0
// Checks on this Mac what lean/Arm64/MacOS/Process.lean says that `write` and the calls of Calls.lean
// leave behind: only X0, X1, X18 and the flags may change, C tells of an error, and X0 is then its number.
// The others change memory only where Calls.lean says, and no more bytes than they answer. Each call is one
// SVC between two signals, whose handler sees every register.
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
#include <sys/stat.h>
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

#define CHECK(ok, ...) \
  do { if (!(ok)) { bad++; printf("call %d: ", i); printf(__VA_ARGS__); puts(""); } } while (0)

static int check_registers(int i) {
  int bad = 0;
  CHECK(stage == 2 && after.pc == before.pc + 4, "PC is %llx", after.pc);
  for (int r = 2; r < 32; r++)
    if (r != 18) CHECK(after.x[r] == before.x[r], "X%d changed", r);
  CHECK(!memcmp(after.v, before.v, sizeof after.v), "a vector register changed");
  if (after.flags >> 29 & 1) CHECK(after.x[0] != 0 && after.x[0] < 4096, "error %llu", after.x[0]);
  return bad;
}

// The calls of Calls.lean: the number, the argument with the address that macOS writes to, or 0, and how many bytes
// it writes, or 0 if argument 2 says how many
static const struct { int number, fills, size; } others[] = {
  {3, 1, 0}, {6, 0, 0}, {153, 1, 0}, {154, 0, 0}, {199, 0, 0}, {339, 1, sizeof(struct stat)}, {463, 0, 0},
  {470, 2, sizeof(struct stat)}, {472, 0, 0}, {488, 0, 0},
};

// In an empty folder, with names of files that may be there. All that these calls can use is in `data`.
static int check_others(int calls, uint8_t *data) {
  enum { SIZE = 65536, PATHS = 60000 };
  static uint8_t old[SIZE];
  static const char *names[] = {"a", "b", "folder", "folder/c", "", ".", "nowhere/x"};
  int bad = 0, errors = 0, filled = 0, partial = 0;
  for (int i = 0; i < calls && bad < 10; i++) {
    int k = arc4random_uniform(10);
    if (k > 7 && arc4random_uniform(6)) k = 6;  // not too many files go away
    int n = arc4random_uniform(4) ? arc4random_uniform(3000) : 0;
    for (int r = 0; r < 31; r++) before.x[r] = random64();
    for (int r = 0; r < 32; r++) before.v[r] = (__uint128_t)random64() << 64 | random64();
    arc4random_buf(data, SIZE);
    char *one = (char *)data + PATHS, *two = one + 100;
    strcpy(one, names[arc4random_uniform(7)]), strcpy(two, names[arc4random_uniform(7)]);
    if (!arc4random_uniform(20)) memset(one, 'a', 1500);  // a name that is too long
    uint64_t room = (uint64_t)data + arc4random_uniform(4096);
    uint64_t file = (random64() << 32) | (uint32_t)(arc4random_uniform(8) + 20), here = (random64() << 32) | (uint32_t)-2;
    if (!arc4random_uniform(8)) file = 0;  // the input, which is a pipe
    uint64_t *x = before.x;
    x[0] = file;
    switch (others[k].number) {
      case 3: x[1] = room, x[2] = n; break;
      case 153: case 154: x[1] = room, x[2] = n, x[3] = arc4random_uniform(5000); break;
      case 199: x[1] = arc4random_uniform(5000) - 100ll, x[2] = arc4random_uniform(4); break;
      case 339: x[1] = room; break;
      case 463: {
        static const int flags[] = {O_RDONLY, O_WRONLY, O_RDWR, O_RDWR | O_CREAT, O_RDWR | O_CREAT | O_EXCL, O_RDWR | O_TRUNC,
                                    O_RDONLY | O_DIRECTORY, O_WRONLY | O_APPEND | O_CREAT};
        x[0] = here, x[1] = (uint64_t)one, x[2] = flags[arc4random_uniform(8)] | O_CLOEXEC, x[3] = 0600; break;
      }
      case 470: x[0] = here, x[1] = (uint64_t)one, x[2] = room, x[3] = arc4random_uniform(2) * 0x20; break;
      case 472: x[0] = here, x[1] = (uint64_t)one, x[2] = 0; break;
      case 488: x[0] = here, x[1] = (uint64_t)one, x[2] = here, x[3] = (uint64_t)two, x[4] = 0; break;
    }
    x[16] = others[k].number;
    x[31] = (uint64_t)data + SIZE - 16 * arc4random_uniform(100);
    before.pc = (uint64_t)code;
    before.flags = (uint32_t)random64();
    memcpy(old, data, SIZE);
    stage = 0;
    __builtin_debugtrap();
    bad += check_registers(i);
    int error = after.flags >> 29 & 1;
    size_t may = 0;
    if (others[k].fills && !error) may = others[k].size ? (size_t)others[k].size : after.x[0];
    CHECK(others[k].size || !others[k].fills || error || may <= (size_t)n, "%d gave %zu of %d bytes", others[k].number, may, n);
    size_t from = others[k].fills ? before.x[others[k].fills] - (uint64_t)data : 0;
    CHECK(!memcmp(data, old, from) && !memcmp(data + from + may, old + from + may, SIZE - from - may),
          "%d changed other memory", others[k].number);
    errors += error, filled += may != 0, partial += may && !others[k].size && may < (size_t)n;
    if (!error && others[k].number == 463) {  // it gets one of the numbers that the others use
      dup2((int)after.x[0], 20 + arc4random_uniform(8));
      close((int)after.x[0]);
    }
  }
  printf("%d calls of the others, %d errors, %d put something into memory, %d of them less than there is room for: "
         "%d differ\n", calls, errors, filled, partial, bad);
  return bad;
}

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
    bad += check_registers(i);
    if (!error) CHECK(after.x[0] <= bytes, "wrote %llu of %zu bytes", after.x[0], bytes);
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
  char folder[] = "/tmp/arm64-syscalls-XXXXXX";
  int given[2];
  if (!mkdtemp(folder) || chdir(folder) || mkdir("folder", 0700) || pipe(given)) { perror("setup"); return 2; }
  // The input always has a few bytes, or nobody would answer a read.
  dup2(given[0], 0);
  fcntl(0, F_SETFL, O_NONBLOCK);
  for (int k = 0; k < 60; k++) (void)!write(given[1], data, 1000);
  bad += check_others(calls, data);
  // The calls may have moved any of the files into another.
  char command[64];
  snprintf(command, sizeof command, "rm -rf %s", folder);
  if (chdir("/") || system(command)) printf("%s remains\n", folder);
  return bad != 0;
}
