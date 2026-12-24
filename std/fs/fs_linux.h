/* Directories are read with the system call, never through `DIR`. */
#include <errno.h>
#include <string.h>
#include <sys/random.h>
#include <sys/syscall.h>
#include <unistd.h>

__attribute__((unused)) static inline ssize_t dfs_getdents(int fd, uint8_t *buf, size_t n) {
    return (ssize_t)syscall(SYS_getdents64, fd, buf, n);
}

/* A `linux_dirent64`: inode 8 bytes, offset 8, record length 2, type 1, then the name. */
__attribute__((unused)) static inline char *dfs_dirent(uint8_t *buf, size_t at, size_t *next) {
    uint16_t len = 0;
    memcpy(&len, buf + at + 16, sizeof len);
    *next = at + len;
    return (char *)(buf + at + 19);
}
