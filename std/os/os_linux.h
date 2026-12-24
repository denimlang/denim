/* The environment is a variable of the C library. */
__attribute__((unused)) static inline char ***dos_environ(void) {
    extern char **environ;
    return &environ;
}
