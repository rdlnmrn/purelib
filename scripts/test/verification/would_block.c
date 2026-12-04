/* Force one transient cancellation send failure in the native client. */
#define _GNU_SOURCE
#include <errno.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>
ssize_t send(int fd, const void *bytes, size_t length, int flags) {
    static int denied;
    if (length == 1 && *(const char *)bytes == 'C' && (flags & MSG_DONTWAIT) && !denied++) {
        errno = EAGAIN;
        return -1;
    }
    return syscall(SYS_sendto, fd, bytes, length, flags, 0, 0);
}
