/* musl has no `backtrace`, and a Denim crash report is read from its return addresses.
   This is the one function of glibc's <execinfo.h> that the runtime calls. */
#ifndef DENIM_EXECINFO_H
#define DENIM_EXECINFO_H

/* Stores up to `size` return addresses of the calling thread, innermost first, and
   returns how many. It follows frame pointers, so every frame it should report has to
   be compiled with `-fno-omit-frame-pointer`. */
int backtrace(void **buffer, int size);

#endif
