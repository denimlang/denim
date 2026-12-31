/* Raw Linux syscall shims for Denim's runtime, compiled outside `-std=c11 -pedantic`
   generated C so emitted Denim code contains no inline assembly or libc/POSIX headers.
   Symbols use the `denim_sys_` prefix so they never clash with musl. */

#include <stddef.h>
#include <stdint.h>

#if defined(__linux__)

#if defined(__x86_64__)

static inline intptr_t denim_syscall1(intptr_t n, intptr_t a1) {
    intptr_t ret;
    __asm__ volatile("syscall"
                     : "=a"(ret)
                     : "a"(n), "D"(a1)
                     : "rcx", "r11", "memory");
    return ret;
}

static inline intptr_t denim_syscall3(intptr_t n, intptr_t a1, intptr_t a2, intptr_t a3) {
    intptr_t ret;
    __asm__ volatile("syscall"
                     : "=a"(ret)
                     : "a"(n), "D"(a1), "S"(a2), "d"(a3)
                     : "rcx", "r11", "memory");
    return ret;
}

static inline intptr_t denim_syscall4(intptr_t n, intptr_t a1, intptr_t a2, intptr_t a3, intptr_t a4) {
    intptr_t ret;
    register intptr_t r10 __asm__("r10") = a4;
    __asm__ volatile("syscall"
                     : "=a"(ret)
                     : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10)
                     : "rcx", "r11", "memory");
    return ret;
}

__attribute__((naked)) static void denim_sys_sigreturn(void) {
    __asm__ volatile("mov $15, %%eax\n\tsyscall\n\t" ::: "memory");
}

#define DENIM_NR_WRITE        1
#define DENIM_NR_CLOSE        3
#define DENIM_NR_RT_SIGACTION 13
#define DENIM_NR_GETPID       39
#define DENIM_NR_GETTID       186
#define DENIM_NR_EXIT_GROUP   231
#define DENIM_NR_TGKILL       234
#define DENIM_NR_OPENAT       257
#define DENIM_NR_PRLIMIT64    302
#define DENIM_SA_RESTORER     0x04000000UL

#elif defined(__aarch64__)

static inline intptr_t denim_syscall1(intptr_t n, intptr_t a1) {
    register intptr_t x8 __asm__("x8") = n;
    register intptr_t x0 __asm__("x0") = a1;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8) : "memory");
    return x0;
}

static inline intptr_t denim_syscall3(intptr_t n, intptr_t a1, intptr_t a2, intptr_t a3) {
    register intptr_t x8 __asm__("x8") = n;
    register intptr_t x0 __asm__("x0") = a1;
    register intptr_t x1 __asm__("x1") = a2;
    register intptr_t x2 __asm__("x2") = a3;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
    return x0;
}

static inline intptr_t denim_syscall4(intptr_t n, intptr_t a1, intptr_t a2, intptr_t a3, intptr_t a4) {
    register intptr_t x8 __asm__("x8") = n;
    register intptr_t x0 __asm__("x0") = a1;
    register intptr_t x1 __asm__("x1") = a2;
    register intptr_t x2 __asm__("x2") = a3;
    register intptr_t x3 __asm__("x3") = a4;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
}

#define DENIM_NR_OPENAT       56
#define DENIM_NR_CLOSE        57
#define DENIM_NR_WRITE        64
#define DENIM_NR_EXIT_GROUP   94
#define DENIM_NR_TGKILL       131
#define DENIM_NR_RT_SIGACTION 134
#define DENIM_NR_GETPID       172
#define DENIM_NR_GETTID       178
#define DENIM_NR_PRLIMIT64    261

#else
#error "unsupported Linux architecture for denim_sys_*"
#endif

struct denim_ksigaction {
    void (*sa_handler_fn)(int);
    unsigned long sa_flags;
    void (*sa_restorer)(void);
    uint64_t sa_mask;
};

static void denim_sys_set_sigpipe(void (*handler)(int)) {
    struct denim_ksigaction act;
    act.sa_handler_fn = handler;
#if defined(__x86_64__)
    act.sa_flags = DENIM_SA_RESTORER;
    act.sa_restorer = denim_sys_sigreturn;
#else
    act.sa_flags = 0;
    act.sa_restorer = (void (*)(void))0;
#endif
    act.sa_mask = 0;
    (void)denim_syscall4(DENIM_NR_RT_SIGACTION, 13 /* SIGPIPE */, (intptr_t)&act, 0, (intptr_t)sizeof(act.sa_mask));
}

intptr_t denim_sys_write(int fd, const void *buf, size_t n) {
    return denim_syscall3(DENIM_NR_WRITE, (intptr_t)fd, (intptr_t)buf, (intptr_t)n);
}

int denim_sys_open_trunc(const char *path) {
    /* AT_FDCWD = -100, O_WRONLY|O_CREAT|O_TRUNC = 01101 (577), mode = 0666. */
    return (int)denim_syscall4(DENIM_NR_OPENAT, -100, (intptr_t)path, 01101, 0666);
}

int denim_sys_close(int fd) {
    return (int)denim_syscall1(DENIM_NR_CLOSE, (intptr_t)fd);
}

_Noreturn void denim_sys_exit(int code) {
    (void)denim_syscall1(DENIM_NR_EXIT_GROUP, (intptr_t)code);
    for (;;) {
    }
}

/* The soft limit of the stack in bytes, all ones for no limit, 0 when it cannot be had. */
uint64_t denim_sys_stack_limit(void) {
    uint64_t limit[2] = {0, 0};
    intptr_t failed = denim_syscall4(DENIM_NR_PRLIMIT64, 0, 3 /* RLIMIT_STACK */, 0, (intptr_t)limit);
    return failed == 0 ? limit[0] : 0;
}

void denim_sys_sigpipe_ignore(void) {
    denim_sys_set_sigpipe((void (*)(int))1 /* SIG_IGN */);
}

void denim_sys_sigpipe_raise(void) {
    denim_sys_set_sigpipe((void (*)(int))0 /* SIG_DFL */);
    intptr_t pid = denim_syscall1(DENIM_NR_GETPID, 0);
    intptr_t tid = denim_syscall1(DENIM_NR_GETTID, 0);
    (void)denim_syscall3(DENIM_NR_TGKILL, pid, tid, 13 /* SIGPIPE */);
    denim_sys_exit(141);
}

/* Frame-pointer unwind for static Linux binaries; matches lib/targets/linux/execinfo.c. */
struct denim_sys_frame {
    const struct denim_sys_frame *caller;
    void *return_address;
};

#define DENIM_SYS_FRAME_STEP_MAX ((uintptr_t)1 << 23)

__attribute__((noinline)) int denim_sys_backtrace(void **buffer, int size) {
    const struct denim_sys_frame *frame = __builtin_frame_address(0);
    int n = 0;
    while (frame != 0 && n < size && frame->return_address != 0) {
        buffer[n] = frame->return_address;
        n++;
        uintptr_t here = (uintptr_t)frame;
        uintptr_t next = (uintptr_t)frame->caller;
        if (next <= here || next - here > DENIM_SYS_FRAME_STEP_MAX || next % sizeof(void *) != 0) {
            break;
        }
        frame = frame->caller;
    }
    return n;
}

#endif
