/* What `std.proc` cannot say in an `extern fn`: flag values, variadic calls, structures, and
   the macros that take a status apart. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

/* A copy of `fd` above the three standard numbers, closed when another program starts. */
__attribute__((unused)) static inline int dproc_move_up(int fd) { return fcntl(fd, F_DUPFD_CLOEXEC, 3); }

__attribute__((unused)) static inline void dproc_nonblock(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0) { (void)fcntl(fd, F_SETFL, flags | O_NONBLOCK); }
}

/* Waits until one of the three can go on; -1 stands for none. 1: `input` takes more, 2: nobody
   reads `input`, 4 and 8: `out` and `err` have something. -1 on failure. */
__attribute__((unused)) static inline int dproc_poll(int input, int out, int err) {
    struct pollfd ends[3] = {{input, POLLOUT, 0}, {out, POLLIN, 0}, {err, POLLIN, 0}};
    if (poll(ends, 3, -1) < 0) { return -1; }
    int ready = 0;
    if ((ends[0].revents & (POLLERR | POLLHUP | POLLNVAL)) != 0) { ready |= 2; }
    else if ((ends[0].revents & POLLOUT) != 0) { ready |= 1; }
    if (ends[1].revents != 0) { ready |= 4; }
    if (ends[2].revents != 0) { ready |= 8; }
    return ready;
}

_Static_assert(sizeof(struct sigaction) <= 256, "denim: struct sigaction fits in 256 bytes");

__attribute__((unused)) static inline void dproc_sigpipe_ignore(uint64_t *saved) {
    struct sigaction ignore, old;
    memset(&ignore, 0, sizeof ignore);
    memset(&old, 0, sizeof old);
    ignore.sa_handler = SIG_IGN;
    (void)sigaction(SIGPIPE, &ignore, &old);
    memcpy(saved, &old, sizeof old);
}

__attribute__((unused)) static inline void dproc_sigpipe_restore(const uint64_t *saved) {
    struct sigaction old;
    memcpy(&old, saved, sizeof old);
    (void)sigaction(SIGPIPE, &old, NULL);
}

__attribute__((unused)) static inline void dproc_sigpipe_default(void) { (void)signal(SIGPIPE, SIG_DFL); }

/* The environment is a variable of the C library, which no `extern fn` can name. */
__attribute__((unused)) static inline char ***dproc_environ(void) {
    extern char **environ;
    return &environ;
}

/* Waits for `pid`. Gives its exit code, or -1 with the signal that ended it in `signal`. */
__attribute__((unused)) static inline int dproc_wait(int pid, int *signal) {
    int status = 0;
    *signal = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) { return 255; }
    }
    if (WIFEXITED(status)) { return WEXITSTATUS(status); }
    if (WIFSIGNALED(status)) {
        *signal = WTERMSIG(status);
        return -1;
    }
    return 255;
}
