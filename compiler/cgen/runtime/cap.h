/* Capability handles and the context, before user types. */
#ifdef DENIM_USE_CAP_TYPEDEFS

typedef struct denim_rt_fs_vtable denim_rt_fs_vtable;
typedef struct { void *ctx; const denim_rt_fs_vtable *vt; } denim_rt_cap_Fs;
typedef struct denim_rt_net_vtable denim_rt_net_vtable;
typedef struct { void *ctx; const denim_rt_net_vtable *vt; } denim_rt_cap_Net;
typedef struct denim_rt_proc_vtable denim_rt_proc_vtable;
typedef struct { void *ctx; const denim_rt_proc_vtable *vt; } denim_rt_cap_Proc;
typedef struct denim_rt_vars_vtable denim_rt_vars_vtable;
typedef struct { void *ctx; const denim_rt_vars_vtable *vt; } denim_rt_cap_Vars;
typedef struct denim_rt_clock_vtable denim_rt_clock_vtable;
typedef struct { void *ctx; const denim_rt_clock_vtable *vt; } denim_rt_cap_Clock;
typedef struct denim_rt_random_vtable denim_rt_random_vtable;
typedef struct { void *ctx; const denim_rt_random_vtable *vt; } denim_rt_cap_Random;
typedef struct { void *ctx; const denim_rt_alloc_vtable *vt; } denim_rt_cap_Alloc;
typedef struct {
    denim_rt_cap_Fs fs;
    denim_rt_cap_Net net;
    denim_rt_cap_Proc proc;
    denim_rt_cap_Vars vars;
    denim_rt_cap_Clock clock;
    denim_rt_cap_Random random;
    denim_rt_cap_Alloc alloc;
} denim_rt_context;
static denim_rt_context denim_rt_ctx;
#endif
