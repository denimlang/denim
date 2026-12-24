/* What `std.fs` cannot say in an `extern fn`: flag values, `struct stat`, and names that
   would clash with its own functions. No logic belongs here. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

/* `how`: 0 read, 1 write an empty file, 2 append, 3 a directory. */
__attribute__((unused)) static inline int dfs_open(const char *path, int how) {
    int flags = O_RDONLY;
    if (how == 1) { flags = O_WRONLY | O_CREAT | O_TRUNC; }
    if (how == 2) { flags = O_WRONLY | O_CREAT | O_APPEND; }
    if (how == 3) { flags = O_RDONLY | O_NONBLOCK | O_DIRECTORY; }
    /* A program started by `std.proc` must not inherit an open file. */
    return open(path, flags | O_CLOEXEC, 0666);
}

__attribute__((unused)) static inline ssize_t dfs_read(int fd, void *buf, size_t n) { return read(fd, buf, n); }

__attribute__((unused)) static inline ssize_t dfs_write(int fd, const void *buf, size_t n) { return write(fd, buf, n); }

/* `kind`: 1 file or anything else, 2 folder, 3 link. */
__attribute__((unused)) static inline int dfs_stat(const char *path, int follow, uint8_t *kind, int64_t *size,
                                uint32_t *mode, int64_t *sec, int64_t *nsec) {
    struct stat st;
    if (fstatat(AT_FDCWD, path, &st, follow != 0 ? 0 : AT_SYMLINK_NOFOLLOW) != 0) { return -1; }
    *kind = (uint8_t)(S_ISLNK(st.st_mode) ? 3 : (S_ISDIR(st.st_mode) ? 2 : 1));
    *size = st.st_size > 0 ? (int64_t)st.st_size : 0;
    *mode = (uint32_t)(st.st_mode & 07777u);
#if defined(__APPLE__)
    *sec = (int64_t)st.st_mtimespec.tv_sec;
    *nsec = (int64_t)st.st_mtimespec.tv_nsec;
#else
    *sec = (int64_t)st.st_mtim.tv_sec;
    *nsec = (int64_t)st.st_mtim.tv_nsec;
#endif
    return 0;
}

__attribute__((unused)) static inline int dfs_mkdir(const char *path, unsigned mode) { return mkdir(path, (mode_t)mode); }

__attribute__((unused)) static inline int dfs_rename(const char *from, const char *to) { return rename(from, to); }
