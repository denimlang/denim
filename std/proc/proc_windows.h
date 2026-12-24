/* Everything that needs a structure of Windows. */
#include <windows.h>
#include <stdint.h>
#include <string.h>

/* A pipe that no program started here inherits unless `dproc_spawn` hands it on. */
__attribute__((unused)) static inline int dproc_pipe(uint64_t *r, uint64_t *w) {
    HANDLE read_end = NULL, write_end = NULL;
    if (!CreatePipe(&read_end, &write_end, NULL, 0)) { return 0; }
    *r = (uint64_t)(uintptr_t)read_end;
    *w = (uint64_t)(uintptr_t)write_end;
    return 1;
}

/* A write takes what there is room for and returns. */
__attribute__((unused)) static inline int dproc_nowait(void *pipe) {
    DWORD mode = PIPE_NOWAIT;
    return SetNamedPipeHandleState(pipe, &mode, NULL, NULL);
}

/* Starts the program with these three standard handles, of which it inherits copies and no
   other handle of this program. Gives 0, or what `GetLastError` said. */
__attribute__((unused)) static inline unsigned long dproc_spawn(const uint16_t *app, uint16_t *line, uint16_t *env,
                                  const uint16_t *dir, uint64_t input, uint64_t out, uint64_t err,
                                  uint64_t *process) {
    uint64_t given[3] = {input, out, err};
    HANDLE ends[3] = {NULL, NULL, NULL};
    HANDLE list[3];
    DWORD count = 0;
    for (int i = 0; i < 3; i++) {
        HANDLE from = (HANDLE)(uintptr_t)given[i];
        if (from != NULL && from != INVALID_HANDLE_VALUE &&
            DuplicateHandle(GetCurrentProcess(), from, GetCurrentProcess(), &ends[i], 0, TRUE,
                            DUPLICATE_SAME_ACCESS)) {
            list[count++] = ends[i];
        }
    }
    STARTUPINFOEXW start;
    PROCESS_INFORMATION made;
    memset(&start, 0, sizeof start);
    memset(&made, 0, sizeof made);
    start.StartupInfo.cb = sizeof start;
    start.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    start.StartupInfo.hStdInput = ends[0];
    start.StartupInfo.hStdOutput = ends[1];
    start.StartupInfo.hStdError = ends[2];
    DWORD failed = 0;
    SIZE_T size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    LPPROC_THREAD_ATTRIBUTE_LIST attributes = HeapAlloc(GetProcessHeap(), 0, size);
    if (attributes == NULL || !InitializeProcThreadAttributeList(attributes, 1, 0, &size)) {
        failed = ERROR_NOT_ENOUGH_MEMORY;
    } else {
        start.lpAttributeList = attributes;
        if (count > 0 && !UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, list,
                                                    count * sizeof(HANDLE), NULL, NULL)) {
            failed = GetLastError();
        } else if (!CreateProcessW((const wchar_t *)app, (wchar_t *)line, NULL, NULL, count > 0,
                                   EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT, env,
                                   (const wchar_t *)dir, &start.StartupInfo, &made)) {
            failed = GetLastError();
        }
        DeleteProcThreadAttributeList(attributes);
    }
    if (attributes != NULL) { HeapFree(GetProcessHeap(), 0, attributes); }
    for (int i = 0; i < 3; i++) {
        if (ends[i] != NULL) { CloseHandle(ends[i]); }
    }
    if (failed == 0) {
        CloseHandle(made.hThread);
        *process = (uint64_t)(uintptr_t)made.hProcess;
    }
    return failed;
}
