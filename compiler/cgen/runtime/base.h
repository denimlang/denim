/* What every program may use before anything else. */
#ifdef DENIM_USE_ASSUME

#if defined(__clang__)
#define DENIM_ASSUME(x) __builtin_assume(x)
#elif defined(__GNUC__) && __GNUC__ >= 13
#define DENIM_ASSUME(x) __attribute__((assume(x)))
#else
#define DENIM_ASSUME(x) ((void)0)
#endif
#endif
#ifdef DENIM_USE_OVERFLOW_BUILTINS

#if !defined(DENIM_NO_OVERFLOW_BUILTINS) && defined(__has_builtin)
#if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
#define DENIM_HAS_OVERFLOW_BUILTINS 1
#endif
#endif
#endif
