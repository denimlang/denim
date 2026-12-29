/* Minimal PE entry object for pure Denim programs on Windows, linked with -nostdlib.
   Initializes UCRT narrow argv and environment, hooks atexit into UCRT, and calls main. */

extern int _configure_narrow_argv(int mode);
extern void _initialize_narrow_environment(void);
extern int *__p___argc(void);
extern char ***__p___argv(void);
extern int _crt_atexit(void (*)(void));
extern _Noreturn void exit(int);
extern int main(int argc, char **argv);

int _fltused = 1;

void __main(void) {}

int atexit(void (*fn)(void)) {
    return _crt_atexit(fn);
}

void mainCRTStartup(void) {
    (void)_configure_narrow_argv(1);
    _initialize_narrow_environment();
    int argc = *__p___argc();
    char **argv = *__p___argv();
    exit(main(argc, argv));
}
