// SPDX-License-Identifier: Apache-2.0
// Runs an executable on the model, with macOS to answer its system calls:
//   kernel ARM64-RUN [--steps] FILE ARGUMENTS
// This starts `arm64-run`, does the calls that it asks for, and gives back the answers. The program gets
// the variables and the open files that this one has. A path that it passes must end with a zero.
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

enum { ASKS = 200, ANSWERS = 201 };  // so that files which the program opens get the usual numbers

static void need(int ok, const char *what) {
  if (!ok) { perror(what); _exit(70); }
}

static int take(void *to, size_t size) {
  for (size_t done = 0; done < size;) {
    ssize_t more = read(ASKS, (char *)to + done, size - done);
    need(more >= 0, "read");
    if (!more) return 0;
    done += more;
  }
  return 1;
}

static uint64_t word(void) {
  uint64_t it;
  need(take(&it, 8), "a word");
  return it;
}

static void give(const void *from, size_t size) {
  for (size_t done = 0; done < size;) {
    ssize_t more = write(ANSWERS, (const char *)from + done, size - done);
    need(more > 0, "write");
    done += more;
  }
}

static uint64_t call(uint64_t number, uint64_t x[8], uint64_t *failed) {
  register uint64_t x0 __asm__("x0") = x[0], x1 __asm__("x1") = x[1], x2 __asm__("x2") = x[2];
  register uint64_t x3 __asm__("x3") = x[3], x4 __asm__("x4") = x[4], x5 __asm__("x5") = x[5];
  register uint64_t x6 __asm__("x6") = x[6], x7 __asm__("x7") = x[7], x16 __asm__("x16") = number;
  uint64_t error;
  __asm__ volatile("svc #0x80\n\tcset %1, cs"
                   : "+r"(x0), "=r"(error), "+r"(x1)
                   : "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x6), "r"(x7), "r"(x16) : "cc", "memory");
  *failed = error;
  return x0;
}

int main(int argc, char **argv, char **variables) {
  need(argc > 2, "usage: kernel ARM64-RUN [--steps] FILE ARGUMENTS");
  int asks[2], answers[2], many = 0;
  char path_from[100], path_to[100], count[20];
  need(!pipe(asks) && !pipe(answers), "pipe");
  while (variables[many]) many++;
  char **command = calloc(argc + many + 10, sizeof *command);
  int n = 0, at = 1;
  command[n++] = argv[at++];
  snprintf(path_from, sizeof path_from, "/dev/fd/%d", ANSWERS + 2);
  snprintf(path_to, sizeof path_to, "/dev/fd/%d", ASKS + 2);
  command[n++] = "--ask", command[n++] = path_from, command[n++] = path_to;
  if (!strcmp(argv[at], "--steps")) command[n++] = argv[at++];
  snprintf(count, sizeof count, "%d", many);
  command[n++] = "--variables", command[n++] = count;
  for (int i = 0; i < many; i++) command[n++] = variables[i];
  while (at < argc) command[n++] = argv[at++];
  pid_t child = fork();
  need(child >= 0, "fork");
  if (!child) {
    dup2(answers[0], ANSWERS + 2), dup2(asks[1], ASKS + 2);
    close(asks[0]), close(asks[1]), close(answers[0]), close(answers[1]);
    execv(command[0], command);
    need(0, command[0]);
  }
  dup2(asks[0], ASKS), dup2(answers[1], ANSWERS);
  close(asks[0]), close(asks[1]), close(answers[0]), close(answers[1]);
  signal(SIGPIPE, SIG_DFL);
  for (uint64_t number; take(&number, 8);) {
    uint64_t x[8], failed, size;
    void *mine[8] = {0};
    for (int i = 0; i < 8; i++) x[i] = word();
    for (uint64_t left = word(); left; left--) {
      uint64_t index = word();
      size = word();
      need((mine[index] = malloc(size + 1)) != 0, "malloc");
      take(mine[index], size);
      x[index] = (uint64_t)mine[index];
    }
    uint64_t filled = word();
    size = word();
    if (filled) {
      need((mine[filled] = calloc(size + 1, 1)) != 0, "malloc");
      x[filled] = (uint64_t)mine[filled];
    }
    uint64_t answer[3];
    answer[1] = call(number, x, &failed);
    answer[0] = failed;
    // `read` says how much it put there, and `fstat` always fills all.
    answer[2] = !filled || failed ? 0 : size == 144 && number > 200 ? size : answer[1];
    give(answer, sizeof answer);
    if (answer[2]) give(mine[filled], answer[2]);
    for (int i = 0; i < 8; i++) free(mine[i]);
  }
  int status;
  waitpid(child, &status, 0);
  return WIFEXITED(status) ? WEXITSTATUS(status) : 70;
}
