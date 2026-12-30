// SPDX-License-Identifier: Apache-2.0
// What Rattle's standard library asks of Linux, answered by macOS.
//
// The library knows x86-64 Linux's numbers and structs. So each `sys_` function takes and gives those, and an answer
// from -4095 to -1 is minus Linux's number for an error. These are all the calls that the reference's
// front end knows.

#include "rattle.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <os/os_sync_wait_on_address.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

// ---- Errors

enum { LINUX_EINVAL = 22 };

static int linux_error(int error) {
  if (error <= 34 && error != EDEADLK) return error;  // the two agree this far, but for 11
  switch (error) {
    case EDEADLK: return 35;
    case EAGAIN: return 11;
    case EINPROGRESS: return 115;
    case ENOTSUP: case EOPNOTSUPP: return 95;
    case ECONNRESET: return 104;
    case ENOBUFS: return 105;
    case ETIMEDOUT: return 110;
    case ELOOP: return 40;
    case ENAMETOOLONG: return 36;
    case ENOTEMPTY: return 39;
    case EDQUOT: return 122;
    case ESTALE: return 116;
    case ENOLCK: return 37;
    case ENOSYS: return 38;
    case EOVERFLOW: return 75;
    case ECANCELED: return 125;
    case EILSEQ: return 84;
    case EBADMSG: return 74;
    case EPROTO: return 71;
    case ENOATTR: return 61;
    default: return 5;
  }
}

static W failed(int linux_number) { return (W)-(int64_t)linux_number; }
static W answer(int64_t result) { return result < 0 ? failed(linux_error(errno)) : (W)result; }

// ---- Ends

void rattle_overflow(void) { __builtin_trap(); }
void rattle_panic(void) { __builtin_trap(); }

// An operator had no result. `reason` is the `reason_number` of `backend/src/Overflow.antt`.
void rattle_stop(W reason) {
  static const char *const texts[] = {"panicked: arithmetic overflow\n", "panicked: division by zero\n"};
  (void)!write(2, texts[reason], strlen(texts[reason]));
  __builtin_trap();
}
W sys_exit_group(W status) { _exit((int)(status & 0xff)); }

// ---- Pages, of 16 KiB here. The library only gives back whole mappings.

W rattle_map_pages(W size) {
  void *at = mmap(0, size ? size : 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  return at == MAP_FAILED ? 0 : (W)at;
}

W rattle_unmap_pages(W start, W size) { return size ? answer(munmap((void *)start, size)) : 0; }

// Linux moves the pages. Here a new mapping gets a copy, and a failure leaves the old one as it was.
W rattle_remap_pages(W start, W old_size, W new_size) {
  if (!old_size || old_size > new_size) return 0;
  W at = rattle_map_pages(new_size);
  if (!at) return 0;
  memcpy((void *)at, (void *)start, old_size);
  munmap((void *)start, old_size);
  return at;
}

// ---- Threads

enum { MAIN_STACK = 1 << 30, THREAD_STACK = 8 << 20, SPARE_STACK = 64 << 10 };

struct Start { W entry, argument; };

// A pointer to a function is just past a word that has its address.
static void *run_thread(void *given) {
  struct Start start = *(struct Start *)given;
  free(given);
  ((W(*)(W, W))L64((char *)start.entry - 8))(start.argument, 0);
  return 0;
}

static int start_thread(pthread_t *thread, void *(*run)(void *), void *given, size_t stack, int is_detached) {
  pthread_attr_t attributes;
  size_t page = (size_t)getpagesize();
  if (stack > (size_t)1 << 46) return EINVAL;
  if (pthread_attr_init(&attributes)) return ENOMEM;
  int error = pthread_attr_setstacksize(&attributes, (stack + SPARE_STACK + page - 1) / page * page);
  if (!error && is_detached) error = pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
  if (!error) error = pthread_create(thread, &attributes, run, given);
  pthread_attr_destroy(&attributes);
  return error;
}

W rattle_spawn(W entry, W argument, W stack_size) {
  struct Start *start = malloc(sizeof *start);
  pthread_t thread;
  if (!start) return 0;
  *start = (struct Start){entry, argument};
  if (!start_thread(&thread, run_thread, start, stack_size ? stack_size : THREAD_STACK, 1)) return 1;
  free(start);
  return 0;
}

// Any wait may end early, as a futex's may.
W rattle_wait(W word, W expected, W has_limit, W nanoseconds) {
  if (!(has_limit & 0xff)) {
    os_sync_wait_on_address((void *)word, (uint32_t)expected, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE);
  } else if (!nanoseconds) {
    sched_yield();
  } else {
    os_sync_wait_on_address_with_timeout((void *)word, (uint32_t)expected, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE,
                                         OS_CLOCK_MACH_ABSOLUTE_TIME, nanoseconds);
  }
  return 0;
}

W rattle_wake(W word, W count) {
  count = (uint32_t)count;
  if (count == 1) os_sync_wake_by_address_any((void *)word, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE);
  else if (count) os_sync_wake_by_address_all((void *)word, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE);
  return 0;
}

// ---- Reading and writing

W sys_read(W file, W to, W size) { return answer(read((int)file, (void *)to, size > INT_MAX ? INT_MAX : size)); }
W sys_write(W file, W from, W size) {
  return answer(write((int)file, (void *)from, size > INT_MAX ? INT_MAX : size));
}
W sys_pread64(W file, W to, W size, W at) { return answer(pread((int)file, (void *)to, size > INT_MAX ? INT_MAX : size, (off_t)at)); }
W sys_pwrite64(W file, W from, W size, W at) {
  return answer(pwrite((int)file, (void *)from, size > INT_MAX ? INT_MAX : size, (off_t)at));
}
W sys_report(W text, W size) { return sys_write(2, text, size); }

// ---- Paths and descriptors

enum {
  LINUX_O_CREAT = 0x40, LINUX_O_EXCL = 0x80, LINUX_O_NOCTTY = 0x100, LINUX_O_TRUNC = 0x200, LINUX_O_APPEND = 0x400,
  LINUX_O_NONBLOCK = 0x800, LINUX_O_DSYNC = 0x1000, LINUX_O_DIRECTORY = 0x10000, LINUX_O_NOFOLLOW = 0x20000,
  LINUX_O_CLOEXEC = 0x80000, LINUX_O_SYNC = 0x101000,
};

static const struct { int linux_flag, flag; } open_flags[] = {
  {LINUX_O_CREAT, O_CREAT}, {LINUX_O_EXCL, O_EXCL}, {LINUX_O_NOCTTY, O_NOCTTY}, {LINUX_O_TRUNC, O_TRUNC},
  {LINUX_O_APPEND, O_APPEND}, {LINUX_O_NONBLOCK, O_NONBLOCK}, {LINUX_O_DIRECTORY, O_DIRECTORY},
  {LINUX_O_NOFOLLOW, O_NOFOLLOW}, {LINUX_O_CLOEXEC, O_CLOEXEC}, {LINUX_O_SYNC, O_SYNC}, {LINUX_O_DSYNC, O_DSYNC},
};

// It gives -1 for a flag that macOS has nothing like, such as O_TMPFILE or O_PATH.
static int flags_from(int linux_flags) {
  int flags = linux_flags & O_ACCMODE;
  linux_flags &= ~(O_ACCMODE | 0x8000);  // O_LARGEFILE
  for (size_t i = 0; i < sizeof open_flags / sizeof *open_flags; i++)
    if ((linux_flags & open_flags[i].linux_flag) == open_flags[i].linux_flag) {
      flags |= open_flags[i].flag;
      linux_flags &= ~open_flags[i].linux_flag;
    }
  return linux_flags ? -1 : flags;
}

static int folder(W directory) { return (int)directory == -100 ? AT_FDCWD : (int)directory; }

W sys_openat(W directory, W path, W flags, W mode) {
  int own = flags_from((int)flags);
  if (own < 0) return failed(95);
  return answer(openat(folder(directory), (char *)path, own, (mode_t)mode));
}
W sys_open(W path, W flags, W mode) { return sys_openat((W)-100, path, flags, mode); }

// A folder that is being listed keeps its stream here, by its descriptor.
enum { MAX_LISTED = 4096 };
static DIR *listed[MAX_LISTED];
static pthread_mutex_t listing = PTHREAD_MUTEX_INITIALIZER;

static void forget_listing(int file) {
  if (file < 0 || file >= MAX_LISTED) return;
  pthread_mutex_lock(&listing);
  DIR *old = listed[file];
  listed[file] = 0;
  pthread_mutex_unlock(&listing);
  if (old) closedir(old);
}

W sys_close(W file) {
  forget_listing((int)file);
  return answer(close((int)file));
}

W sys_lseek(W file, W offset, W origin) {
  if ((uint32_t)origin > 2) return failed(LINUX_EINVAL);
  forget_listing((int)file);
  return answer(lseek((int)file, (off_t)offset, (int)origin));
}

W sys_getdents64(W given, W buffer, W size) {
  int file = (int)given;
  size = (uint32_t)size;
  if (file < 0 || file >= MAX_LISTED) return failed(24);
  pthread_mutex_lock(&listing);
  if (!listed[file]) {
    int own = fcntl(file, F_DUPFD_CLOEXEC, 0);
    if (own < 0 || !(listed[file] = fdopendir(own))) {
      W error = answer(-1);
      if (own >= 0) close(own);
      pthread_mutex_unlock(&listing);
      return error;
    }
  }
  DIR *stream = listed[file];
  W done = 0;
  for (;;) {
    long before = telldir(stream);
    errno = 0;
    struct dirent *entry = readdir(stream);
    if (!entry) {
      if (errno && !done) done = answer(-1);
      break;
    }
    W length = (19 + entry->d_namlen + 1 + 7) / 8 * 8;
    if (length > size - done) {
      seekdir(stream, before);
      if (!done) done = failed(LINUX_EINVAL);
      break;
    }
    char *to = (char *)buffer + done;
    memset(to, 0, length);
    S64(to, entry->d_ino);
    S64(to + 8, (W)telldir(stream));
    S16(to + 16, length);
    to[18] = (char)entry->d_type;
    memcpy(to + 19, entry->d_name, entry->d_namlen);
    done += length;
  }
  pthread_mutex_unlock(&listing);
  return done;
}

enum { LINUX_NOFOLLOW = 0x100, LINUX_REMOVEDIR = 0x200, LINUX_EMPTY_PATH = 0x1000 };

static W linux_device(dev_t device) {
  W major = (W)major(device), minor = (W)minor(device);
  return major >> 12 << 44 | minor >> 8 << 20 | (major & 0xfff) << 8 | (minor & 0xff);
}

static W give_status(int error, const struct stat *it, char *to) {
  if (error) return answer(-1);
  memset(to, 0, 144);
  S64(to, linux_device(it->st_dev));
  S64(to + 8, it->st_ino);
  S64(to + 16, it->st_nlink);
  S32(to + 24, it->st_mode);
  S32(to + 28, it->st_uid);
  S32(to + 32, it->st_gid);
  S64(to + 40, linux_device(it->st_rdev));
  S64(to + 48, (W)it->st_size);
  S64(to + 56, (W)it->st_blksize);
  S64(to + 64, (W)it->st_blocks);
  memcpy(to + 72, &it->st_atimespec, 16);
  memcpy(to + 88, &it->st_mtimespec, 16);
  memcpy(to + 104, &it->st_ctimespec, 16);
  return 0;
}

static int status_at(W directory, W path, W flags, struct stat *it) {
  if ((flags & LINUX_EMPTY_PATH) && !*(char *)path) return fstat((int)directory, it);
  return fstatat(folder(directory), (char *)path, it, flags & LINUX_NOFOLLOW ? AT_SYMLINK_NOFOLLOW : 0);
}

W sys_fstat(W file, W to) { struct stat it; int error = fstat((int)file, &it); return give_status(error, &it, (char *)to); }
W sys_newfstatat(W directory, W path, W to, W flags) {
  struct stat it;
  int error = status_at(directory, path, flags, &it);
  return give_status(error, &it, (char *)to);
}

static void give_time(char *to, struct timespec it) {
  S64(to, (W)it.tv_sec);
  S32(to + 8, (W)it.tv_nsec);
}

W sys_statx(W directory, W path, W flags, W mask, W given) {
  struct stat it;
  char *to = (char *)given;
  if (status_at(directory, path, flags, &it)) return answer(-1);
  memset(to, 0, 256);
  S32(to, 0xfff);  // the basic fields and the time that it was made
  S32(to + 4, (W)it.st_blksize);
  S32(to + 16, it.st_nlink);
  S32(to + 20, it.st_uid);
  S32(to + 24, it.st_gid);
  S16(to + 28, it.st_mode);
  S64(to + 32, it.st_ino);
  S64(to + 40, (W)it.st_size);
  S64(to + 48, (W)it.st_blocks);
  give_time(to + 64, it.st_atimespec);
  give_time(to + 80, it.st_birthtimespec);
  give_time(to + 96, it.st_ctimespec);
  give_time(to + 112, it.st_mtimespec);
  S32(to + 128, (W)major(it.st_rdev));
  S32(to + 132, (W)minor(it.st_rdev));
  S32(to + 136, (W)major(it.st_dev));
  S32(to + 140, (W)minor(it.st_dev));
  return 0;
}

W sys_renameat2(W from_folder, W from, W to_folder, W to, W flags) {
  unsigned own = (uint32_t)flags == 0 ? 0 : (uint32_t)flags == 1 ? RENAME_EXCL : RENAME_SWAP;
  if ((uint32_t)flags > 2) return failed(LINUX_EINVAL);
  return answer(renameatx_np(folder(from_folder), (char *)from, folder(to_folder), (char *)to, own));
}
W sys_unlinkat(W directory, W path, W flags) {
  W result = answer(unlinkat(folder(directory), (char *)path, flags & LINUX_REMOVEDIR ? AT_REMOVEDIR : 0));
  struct stat it;  // Linux says that a folder is one, and macOS that it isn't permitted
  if (result == failed(1) && !(flags & LINUX_REMOVEDIR) && !status_at(directory, path, LINUX_NOFOLLOW, &it) && S_ISDIR(it.st_mode))
    return failed(21);
  return result;
}

// ---- Starting

_Alignas(16) char rattle_inputs[48];  // the static 2001
W rattle_main(void);

// The library wants the arguments and then the variables in one block, as Linux has them. `rattle_inputs` has the
// first byte of the arguments, the ends of both, the two arrays of pointers, and the end of the second.
static void record_inputs(int argc, char **argv, char **envp) {
  size_t count = 0, size = 1;
  for (int i = 0; i < argc; i++) size += strlen(argv[i]) + 1;
  for (; envp[count]; count++) size += strlen(envp[count]) + 1;
  char **pointers = calloc((size_t)argc + count + 2, sizeof *pointers);
  char *bytes = calloc(size, 1);
  if (!pointers || !bytes) rattle_overflow();
  char *at = bytes, *end_of_arguments;
  for (int i = 0; i < argc; i++) at = stpcpy(pointers[i] = at, argv[i]) + 1;
  end_of_arguments = at;
  for (size_t i = 0; i < count; i++) at = stpcpy(pointers[argc + 1 + i] = at, envp[i]) + 1;
  void *inputs[6] = {bytes, end_of_arguments, at, pointers, pointers + argc + 1, pointers + argc + count + 2};
  memcpy(rattle_inputs, inputs, sizeof inputs);
}

static void *run_main(void *unused) { _exit((int)(rattle_main() & 0xff)); }

// Linux's `main` has a stack as large as memory allows, and macOS's first thread has 8 MiB. So this uses another.
int main(int argc, char **argv, char **envp) {
  pthread_t thread;
  record_inputs(argc, argv, envp);
  signal(SIGPIPE, SIG_IGN);
  if (start_thread(&thread, run_main, 0, MAIN_STACK, 0)) rattle_overflow();
  pthread_join(thread, 0);
  return 1;
}
