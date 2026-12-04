/* Send real ancillary descriptors, then close before the declared payload. */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[2]) <= 0) return 2;
    for (int i = 0; i < 20; i++) {
        int fd = socket(AF_UNIX, SOCK_STREAM, 0);
        struct sockaddr_un address = {.sun_family = AF_UNIX};
        if (fd < 0 || snprintf(address.sun_path, sizeof(address.sun_path), "%s/%d.sock", argv[1], i % atoi(argv[2])) >= (int)sizeof(address.sun_path)) return 3;
        if (connect(fd, (struct sockaddr *)&address, sizeof(address)) != 0) return 4;
        char ready;
        if (read(fd, &ready, 1) != 1 || ready != 'R') return 5;
        if (i % 2) {
            char byte = 'G';
            struct iovec iov = {.iov_base = &byte, .iov_len = 1};
            union { struct cmsghdr alignment; char bytes[CMSG_SPACE(3 * sizeof(int))]; } control = {0};
            struct msghdr message = {.msg_iov = &iov, .msg_iovlen = 1, .msg_control = control.bytes, .msg_controllen = sizeof(control.bytes)};
            struct cmsghdr *header = CMSG_FIRSTHDR(&message);
            header->cmsg_level = SOL_SOCKET;
            header->cmsg_type = SCM_RIGHTS;
            header->cmsg_len = CMSG_LEN(3 * sizeof(int));
            int descriptors[] = {0, 1, 2};
            memcpy(CMSG_DATA(header), descriptors, sizeof(descriptors));
            if (sendmsg(fd, &message, 0) != 1) return 6;
            uint32_t frame[] = {htonl(0x43434c31), htonl(1), 0, htonl(50)};
            if (write(fd, frame, sizeof(frame)) != sizeof(frame)) return 7;
        }
        close(fd);
    }
    return 0;
}
