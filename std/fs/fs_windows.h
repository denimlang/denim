/* Everything that needs a structure of Windows. */
#include <windows.h>
#include <io.h>
#include <bcrypt.h>
#include <winioctl.h>
#include <stdint.h>
#include <string.h>

/* `kind`: 1 file, 2 folder, 3 link. `time` counts 100 ns from 1601. */
__attribute__((unused)) static inline int dfs_info(void *file, uint8_t *kind, int64_t *size, uint32_t *attributes,
                                int64_t *time) {
    BY_HANDLE_FILE_INFORMATION info;
    FILE_ATTRIBUTE_TAG_INFO tag;
    if (!GetFileInformationByHandle(file, &info)) { return 0; }
    if (!GetFileInformationByHandleEx(file, FileAttributeTagInfo, &tag, sizeof tag)) { return 0; }
    *kind = (uint8_t)((info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0 ? 2 : 1);
    if ((info.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0 &&
        (tag.ReparseTag == IO_REPARSE_TAG_SYMLINK || tag.ReparseTag == IO_REPARSE_TAG_MOUNT_POINT)) {
        *kind = 3;
    }
    *size = (int64_t)(((uint64_t)info.nFileSizeHigh << 32) | info.nFileSizeLow);
    *attributes = (uint32_t)info.dwFileAttributes;
    *time = (int64_t)(((uint64_t)info.ftLastWriteTime.dwHighDateTime << 32) |
                      info.ftLastWriteTime.dwLowDateTime);
    return 1;
}

__attribute__((unused)) static inline int dfs_file_size(void *file, int64_t *size) {
    LARGE_INTEGER got;
    if (!GetFileSizeEx(file, &got)) { return 0; }
    *size = (int64_t)got.QuadPart;
    return 1;
}

__attribute__((unused)) static inline int dfs_set_size(void *file, int64_t size) {
    LARGE_INTEGER at;
    at.QuadPart = size;
    return SetFilePointerEx(file, at, NULL, FILE_BEGIN) && SetEndOfFile(file);
}

__attribute__((unused)) static inline size_t dfs_find_size(void) { return sizeof(WIN32_FIND_DATAW); }

__attribute__((unused)) static inline void *dfs_find_first(const uint16_t *pattern, void *data) {
    return FindFirstFileW((const wchar_t *)pattern, (WIN32_FIND_DATAW *)data);
}

__attribute__((unused)) static inline int dfs_find_next(void *find, void *data) {
    return FindNextFileW(find, (WIN32_FIND_DATAW *)data);
}

__attribute__((unused)) static inline uint16_t *dfs_find_name(void *data) {
    return (uint16_t *)((WIN32_FIND_DATAW *)data)->cFileName;
}

/* Where the target of a symbolic link or junction starts in `buf`, and its length. */
__attribute__((unused)) static inline int dfs_reparse_target(uint8_t *buf, unsigned long got, unsigned long *at,
                                          unsigned long *units) {
    uint32_t tag = 0;
    uint16_t names[4];
    if (got < 16) { return 0; }
    memcpy(&tag, buf, 4);
    unsigned long head = tag == IO_REPARSE_TAG_SYMLINK ? 20u
                         : (tag == IO_REPARSE_TAG_MOUNT_POINT ? 16u : 0u);
    if (head == 0u || got < head) { return 0; }
    /* The substitute name, then the one to show. */
    memcpy(names, buf + 8, sizeof names);
    unsigned long off = names[3] > 0 ? names[2] : names[0];
    unsigned long len = names[3] > 0 ? names[3] : names[1];
    if (head + off + len > got) { return 0; }
    *at = head + off;
    *units = len / 2u;
    if (names[3] == 0 && *units >= 4 && memcmp(buf + *at, L"\\??\\", 8) == 0) {
        *at += 8u;
        *units -= 4u;
    }
    return 1;
}

/* Makes the empty folder open as `folder` a junction to `target`. */
__attribute__((unused)) static inline int dfs_junction(void *folder, const uint16_t *target, unsigned long units) {
    unsigned char data[MAXIMUM_REPARSE_DATA_BUFFER_SIZE];
    uint32_t tag = IO_REPARSE_TAG_MOUNT_POINT;
    size_t shown = (size_t)units * 2u;
    size_t substitute = shown + 8u;
    size_t total = 16u + substitute + 2u + shown + 2u;
    if (total > sizeof data) { return 0; }
    memset(data, 0, total);
    uint16_t length = (uint16_t)(total - 8u);
    uint16_t names[4];
    names[0] = 0;
    names[1] = (uint16_t)substitute;
    names[2] = (uint16_t)(substitute + 2u);
    names[3] = (uint16_t)shown;
    memcpy(data, &tag, 4);
    memcpy(data + 4, &length, 2);
    memcpy(data + 8, names, sizeof names);
    memcpy(data + 16, L"\\??\\", 8);
    memcpy(data + 24, target, shown);
    memcpy(data + 16u + substitute + 2u, target, shown);
    DWORD got = 0;
    return DeviceIoControl(folder, FSCTL_SET_REPARSE_POINT, data, (DWORD)total, NULL, 0, &got, NULL);
}
