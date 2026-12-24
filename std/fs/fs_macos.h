/* The layout of `struct dirent` stays on this side. */
#include <dirent.h>
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>

__attribute__((unused)) static inline void *dfs_opendir(const char *path) { return opendir(path); }

__attribute__((unused)) static inline char *dfs_readdir(void *dir) {
    struct dirent *entry = readdir((DIR *)dir);
    return entry != NULL ? entry->d_name : NULL;
}

__attribute__((unused)) static inline int dfs_closedir(void *dir) { return closedir((DIR *)dir); }
