/* The stack test on entry to a recursive function: running out of stack is a crash report
   instead of a segmentation fault. A deep chain of other calls and C code are not covered.
   The limit is the main thread's, so a thread that C starts needs its own before C can call
   back into Denim on it. */
#ifdef DENIM_USE_STACK

/* The lowest address a frame may start at, or 0 for no limit. Only here, so that it can
   become one per thread. */
static uintptr_t denim_rt_stack_limit;

/* Kept free below the limit for the crash report and for the frame that fails the test,
   which is already set up when it is tested. */
#define DENIM_STACK_RESERVE ((uintptr_t)256 * 1024)

#if defined(_WIN32)
extern void GetCurrentThreadStackLimits(uintptr_t *, uintptr_t *);
#elif defined(__APPLE__)
/* Under other names, so that they cannot clash with a program's own bindings. */
extern void *denim_rt_pthread_self(void) __asm__("_pthread_self");
extern void *denim_rt_pthread_stack_top(void *) __asm__("_pthread_get_stackaddr_np");
extern size_t denim_rt_pthread_stack_size(void *) __asm__("_pthread_get_stacksize_np");
#elif defined(__linux__)
extern char **environ;

/* The soft stack limit, or 0 when it cannot be had. All ones is "unlimited". */
#if defined(DENIM_LINUX_SYSCALLS)
extern uint64_t denim_sys_stack_limit(void);
#else
extern int denim_rt_getrlimit(int, uint64_t *) __asm__("getrlimit");
#endif
static uintptr_t denim_rt_stack_rlimit(void) {
#if defined(DENIM_LINUX_SYSCALLS)
    uint64_t soft = denim_sys_stack_limit();
#else
    uint64_t limit[2] = {0, 0};
    uint64_t soft = denim_rt_getrlimit(3 /* RLIMIT_STACK */, limit) == 0 ? limit[0] : 0;
#endif
    return soft == UINT64_MAX ? 0 : (uintptr_t)soft;
}
#endif

/* Called once, at the start of `main`. */
static DENIM_UNUSED void denim_rt_stack_init(void) {
    uintptr_t low = 0;
    uintptr_t size = 0;
#if defined(_WIN32)
    uintptr_t high = 0;
    GetCurrentThreadStackLimits(&low, &high);
    size = high - low;
#elif defined(__APPLE__)
    void *self = denim_rt_pthread_self();
    size = (uintptr_t)denim_rt_pthread_stack_size(self);
    low = (uintptr_t)denim_rt_pthread_stack_top(self) - size;
#elif defined(__linux__)
    /* The stack's top is not told. The environment's strings are just below it. */
    uintptr_t top = (uintptr_t)__builtin_frame_address(0);
    for (char **e = environ; e != NULL && *e != NULL; e++) {
        const char *end = *e;
        while (*end != '\0') { end++; }
        if ((uintptr_t)end > top) { top = (uintptr_t)end; }
    }
    top = (top + 4095u) & ~(uintptr_t)4095u;
    size = denim_rt_stack_rlimit();
    if (size == 0 || size > top) { return; }
    low = top - size;
#endif
    if (size == 0) { return; }
    uintptr_t reserve = size / 4u < DENIM_STACK_RESERVE ? size / 4u : DENIM_STACK_RESERVE;
    denim_rt_stack_limit = low + reserve;
}

/* The frame, not the address of a local: a sanitizer may move locals off the stack. `below`
   is what the calls from here may take before they test for themselves. */
static inline bool denim_rt_stack_low(uint64_t below) {
    uintptr_t frame = (uintptr_t)__builtin_frame_address(0);
    return DENIM_UNLIKELY(frame < denim_rt_stack_limit || frame - denim_rt_stack_limit < below);
}
#endif
