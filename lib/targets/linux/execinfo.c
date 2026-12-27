/* `backtrace` for static musl programs; see execinfo.h. */
#include <stdint.h>
#include <execinfo.h>

/* What both x86_64 and AArch64 put where the frame pointer points. */
struct denim_frame {
    const struct denim_frame *caller;
    void *return_address;
};

/* The stack of the main thread and of a musl thread is far smaller than this, so a
   larger step means the chain has run into something that is not a frame. */
#define DENIM_FRAME_STEP_MAX ((uintptr_t)1 << 23)

__attribute__((noinline)) int backtrace(void **buffer, int size) {
    const struct denim_frame *frame = __builtin_frame_address(0);
    int n = 0;
    while (frame != 0 && n < size && frame->return_address != 0) {
        buffer[n] = frame->return_address;
        n++;
        /* The stack grows down, so a caller's frame is always at a higher address. */
        uintptr_t here = (uintptr_t)frame;
        uintptr_t next = (uintptr_t)frame->caller;
        if (next <= here || next - here > DENIM_FRAME_STEP_MAX || next % sizeof(void *) != 0) {
            break;
        }
        frame = frame->caller;
    }
    return n;
}
