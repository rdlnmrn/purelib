/* Pass a compiler invocation and its actual descriptors to a Clojure worker.
 * This client has no compiler, timeout, cleanup or receipt policy. */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

extern char **environ;
static volatile sig_atomic_t interrupted;
static volatile sig_atomic_t selected = -1;
static volatile sig_atomic_t submitted;
static volatile sig_atomic_t cancellation_sent;
static void notify_cancellation(void) {
    if (selected >= 0 && submitted && !cancellation_sent) {
        char byte = 'C';
        if (send(selected, &byte, 1, MSG_DONTWAIT | MSG_NOSIGNAL) == 1) cancellation_sent = 1;
    }
}
static void cancel(int signal_number) {
    int saved = errno;
    (void)signal_number;
    interrupted = 1;
    notify_cancellation();
    errno = saved;
}
static int transfer(int fd, void *buffer, size_t length, int writing) {
    char *bytes = buffer;
    while (length) {
        if (!writing && submitted) {
            if (interrupted) notify_cancellation();
            struct pollfd response = {.fd = fd, .events = POLLIN};
            int ready = poll(&response, 1, 100);
            if (!ready || (ready < 0 && errno == EINTR)) continue;
            if (ready < 0) return -1;
        }
        ssize_t n = writing ? send(fd, bytes, length, MSG_NOSIGNAL) : read(fd, bytes, length);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return -1;
        bytes += n;
        length -= (size_t)n;
    }
    return 0;
}
static int fail(const char *message) {
    fprintf(stderr, "module client: %s\n", message);
    return 125;
}
int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--abi")) {
        printf("{:file-actions-size %zu :file-actions-align %zu :iovec-size %zu :msghdr-size %zu :cmsghdr-size %zu "
               ":iov-offset %zu :control-offset %zu :flags-offset %zu}\n",
               sizeof(posix_spawn_file_actions_t), _Alignof(posix_spawn_file_actions_t),
               sizeof(struct iovec), sizeof(struct msghdr), sizeof(struct cmsghdr),
               offsetof(struct msghdr, msg_iov), offsetof(struct msghdr, msg_control), offsetof(struct msghdr, msg_flags));
        return 0;
    }
    if (argc < 5) return fail("expected DIRECTORY WORKERS REPORTS COMMAND...");
    int descriptors[3], descriptor_count = 0, descriptor_mask = 0;
    for (int fd = 0; fd < 3; ++fd) {
        if (fcntl(fd, F_GETFD) >= 0) {
            descriptors[descriptor_count++] = fd;
            descriptor_mask |= 1 << fd;
        } else {
            if (errno != EBADF) return fail("cannot inspect inherited descriptor");
            /* Keep later sockets out of the closed stdio slots. The worker
             * receives the original closed state, not this reservation. */
            if (open("/dev/null", O_RDWR | O_CLOEXEC) != fd) return fail("cannot reserve closed descriptor");
        }
    }
    char *end;
    long count = strtol(argv[2], &end, 10);
    if (!*argv[2] || *end || count < 1 || count > 256) return fail("invalid worker count");
    struct pollfd *connections = calloc((size_t)count, sizeof(*connections));
    if (!connections) return fail("cannot allocate connections");
    struct sigaction action = {.sa_handler = cancel};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGTERM, &action, NULL) || sigaction(SIGINT, &action, NULL)) return fail("cannot install cancellation handler");
    for (long i = 0; i < count; ++i) connections[i].fd = -1;
    int candidates = 0, busy;
    do {
        busy = 0;
        for (long n = 0; n < count; ++n) {
            long i = (n + getpid()) % count;
            struct sockaddr_un address = {.sun_family = AF_UNIX};
            int size = snprintf(address.sun_path, sizeof(address.sun_path), "%s/%ld.sock", argv[1], i);
            if (size < 0 || (size_t)size >= sizeof(address.sun_path)) return fail("worker socket path is too long");
            int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
            if (fd < 0) return fail("cannot create worker connection");
            /* A full queue must not hide another worker's admission offer. */
            if (connect(fd, (struct sockaddr *)&address, sizeof(address))) {
                if (errno == EAGAIN || errno == EINPROGRESS) busy = 1;
                close(fd);
                continue;
            }
            int flags = fcntl(fd, F_GETFL);
            if (flags < 0 || fcntl(fd, F_SETFL, flags & ~O_NONBLOCK)) {
                close(fd);
                return fail("cannot configure worker connection");
            }
            connections[i] = (struct pollfd){.fd = fd, .events = POLLIN};
            candidates++;
        }
        if (!candidates && busy && !interrupted) poll(NULL, 0, 10);
    } while (!candidates && busy && !interrupted);
    while (candidates && selected < 0 && !interrupted) {
        if (poll(connections, (nfds_t)count, -1) < 0) {
            if (errno == EINTR) continue;
            return fail("cannot wait for worker admission");
        }
        for (long i = 0; i < count && selected < 0; ++i) {
            if (!connections[i].revents) continue;
            char ready;
            if (read(connections[i].fd, &ready, 1) == 1 && ready == 'R') selected = connections[i].fd;
            else { close(connections[i].fd); connections[i].fd = -1; candidates--; }
        }
    }
    for (long i = 0; i < count; ++i) if (connections[i].fd >= 0 && connections[i].fd != selected) close(connections[i].fd);
    free(connections);
    if (interrupted) { if (selected >= 0) close(selected); return 130; }
    if (selected < 0) return fail("no available Clojure module worker");

    char *cwd = getcwd(NULL, 0);
    if (!cwd) return fail("cannot read compiler working directory");
    size_t envc = 0, length = strlen(argv[3]) + 1 + strlen(cwd) + 1;
    for (int i = 4; i < argc; ++i) length += strlen(argv[i]) + 1;
    for (; environ[envc]; ++envc) length += strlen(environ[envc]) + 1;
    if (length > 8 * 1024 * 1024 || envc > 65536) return fail("compiler invocation exceeds transport bounds");
    char *body = malloc(length), *cursor = body;
    if (!body) return fail("cannot allocate compiler invocation");
#define APPEND(text) do { size_t size = strlen(text) + 1; memcpy(cursor, text, size); cursor += size; } while (0)
    APPEND(argv[3]); APPEND(cwd);
    for (int i = 4; i < argc; ++i) APPEND(argv[i]);
    for (size_t i = 0; i < envc; ++i) APPEND(environ[i]);
#undef APPEND
    char marker = (char)(0x40 | descriptor_mask);
    struct iovec data = {.iov_base = &marker, .iov_len = 1};
    union { struct cmsghdr align; char bytes[CMSG_SPACE(3 * sizeof(int))]; } control = {0};
    struct msghdr message = {.msg_iov = &data, .msg_iovlen = 1};
    if (descriptor_count) {
        message.msg_control = control.bytes; message.msg_controllen = CMSG_SPACE((size_t)descriptor_count * sizeof(int));
        struct cmsghdr *rights = CMSG_FIRSTHDR(&message);
        rights->cmsg_len = CMSG_LEN((size_t)descriptor_count * sizeof(int)); rights->cmsg_level = SOL_SOCKET; rights->cmsg_type = SCM_RIGHTS;
        memcpy(CMSG_DATA(rights), descriptors, (size_t)descriptor_count * sizeof(int));
    }
    ssize_t sent;
    do { sent = sendmsg(selected, &message, MSG_NOSIGNAL); } while (sent < 0 && errno == EINTR);
    uint32_t header[] = {htonl(0x43434c31), htonl((uint32_t)(argc - 4)), htonl((uint32_t)envc), htonl((uint32_t)length)};
    if (sent != 1 || transfer(selected, header, sizeof(header), 1) || transfer(selected, body, length, 1)) return fail("cannot submit compiler invocation");
    free(body); free(cwd);
    submitted = 1;
    if (interrupted) notify_cancellation();
    uint32_t result[2];
    if (transfer(selected, result, sizeof(result), 0)) return fail("worker closed without a completed result");
    size_t diagnostics = ntohl(result[1]);
    if (ntohl(result[0]) > 255 || diagnostics > 65536) return fail("invalid worker result");
    char text[4096];
    while (diagnostics) {
        size_t size = diagnostics < sizeof(text) ? diagnostics : sizeof(text);
        if (transfer(selected, text, size, 0)) return fail("worker closed an incomplete result");
        size_t offset = 0;
        while ((descriptor_mask & 4) && offset < size) {
            ssize_t n = write(STDERR_FILENO, text + offset, size - offset);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0) return fail("cannot write compiler diagnostics");
            offset += (size_t)n;
        }
        diagnostics -= size;
    }
    close(selected);
    return (int)ntohl(result[0]);
}
