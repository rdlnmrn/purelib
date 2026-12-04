#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <math.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static volatile sig_atomic_t interrupted;

static void interrupt(int signum) {
    interrupted = signum;
}

static double now(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time) != 0) {
        perror("clock_gettime");
        exit(1);
    }
    return time.tv_sec + time.tv_nsec / 1e9;
}

static bool valid_timeout(const char *text, double *timeout) {
    char *end;
    if (text[strspn(text, " \t\n\r0123456789.eE+-")] != '\0') return false;
    *timeout = strtod(text, &end);
    if (end != text) end += strspn(end, " \t\n\r");
    return end != text && *end == '\0' && isfinite(*timeout) && *timeout > 0 && *timeout <= 300;
}

struct signaled {
    struct signaled *next;
    long pid;
    int signal;
};

static int signal_children(pid_t leader, int signum, struct signaled **sent) {
    char path[128];
    snprintf(path, sizeof path, "/proc/self/task/%ld/children", (long)getpid());
    FILE *children = fopen(path, "r");
    if (!children) {
        perror(path);
        return -1;
    }
    long pid;
    int failures = 0;
    while (fscanf(children, "%ld", &pid) == 1) {
        struct signaled *previous = *sent;
        while (previous && (previous->pid != pid || previous->signal != signum))
            previous = previous->next;
        if (previous) continue;
        struct signaled *entry = malloc(sizeof *entry);
        if (entry) {
            *entry = (struct signaled){.next = *sent, .pid = pid, .signal = signum};
            *sent = entry;
        }
        int fd = syscall(SYS_pidfd_open, pid, 0);
        if (fd < 0) {
            if (errno != ESRCH) {
                perror("pidfd_open");
                failures++;
            }
            continue;
        }
        /* Direct children stay ours until our wait. The pidfd also identifies
           the original process if it exits before the signal. */
        bool group_signaled = false;
        if (pid == leader) {
            if (kill(-leader, signum) == 0) group_signaled = true;
            else if (errno != ESRCH) {
                perror("kill compiler group");
                failures++;
            }
        }
        if (!group_signaled && syscall(SYS_pidfd_send_signal, fd, signum, NULL, 0) < 0 && errno != ESRCH) {
            perror("pidfd_send_signal");
            failures++;
        }
        close(fd);
    }
    if (ferror(children)) failures++;
    fclose(children);
    return failures ? -1 : 0;
}

static void quote(FILE *file, const char *text) {
    fputc('"', file);
    for (const unsigned char *byte = (const unsigned char *)text; *byte; ++byte) {
        if (*byte == '"' || *byte == '\\') fputc('\\', file);
        if (*byte < 32) fprintf(file, "\\u%04x", (unsigned)*byte);
        else fputc(*byte, file);
    }
    fputc('"', file);
}

struct result {
    int raw;
    int code;
    bool timed_out;
    bool orphaned;
    bool cleanup_error;
    double seconds;
};

static const char *truth(bool value) {
    return value ? "true" : "false";
}

/* mkstemp reserves the temporary name independently of published receipts. */
static bool install_receipt(const char *dir, const char *temporary) {
    const char *suffix = strrchr(temporary, '-') + 1;
    for (unsigned long attempt = 0;; ++attempt) {
        char *target;
        int length = attempt == 0
            ? asprintf(&target, "%s/module-%s.json", dir, suffix)
            : asprintf(&target, "%s/module-%s-%lu.json", dir, suffix, attempt);
        if (length < 0) return false;
        int status = link(temporary, target);
        int error = errno;
        free(target);
        if (status == 0) return true;
        if (error != EEXIST || attempt == ULONG_MAX) {
            errno = error;
            return false;
        }
    }
}

static bool publish(const char *dir, const char *module, char **command,
                    double timeout, struct result result) {
    char *temporary;
    FILE *file = NULL;
    bool installed = false;
    int error;
    if (asprintf(&temporary, "%s/.module-XXXXXX", dir) == -1) return false;
    int fd = mkstemp(temporary);
    if (fd < 0) {
        error = errno;
        free(temporary);
        errno = error;
        return false;
    }
    file = fdopen(fd, "w");
    if (!file) goto done;
    fd = -1;
    fputs("{\"module\":", file);
    quote(file, module);
    fputs(",\"command\":[", file);
    for (size_t index = 0; command[index]; ++index) {
        if (index) fputc(',', file);
        quote(file, command[index]);
    }
    fprintf(file, "],\"supervisor_pid\":%ld,\"exit_code\":%d,\"raw_exit_code\":%d,"
            "\"timed_out\":%s,\"interrupted\":%s,\"errors\":[",
            (long)getpid(), result.code, result.raw, truth(result.timed_out), truth(interrupted != 0));
    if (result.orphaned) quote(file, "command exited with live descendants");
    if (result.cleanup_error) {
        if (result.orphaned) fputc(',', file);
        quote(file, "descendant supervision failed");
    }
    fputs("],\"diagnostics\":[", file);
    if (result.seconds >= 30.0) quote(file, "module reached the 30s integration timing target");
    fprintf(file, "],\"seconds\":%.6f,\"wall_timeout_seconds\":%.6f,"
            "\"termination_grace_seconds\":15}\n", result.seconds, timeout);
    if (fflush(file) != 0 || fsync(fileno(file)) != 0) goto done;
    int close_status = fclose(file);
    file = NULL;
    if (close_status == 0) installed = install_receipt(dir, temporary);
done:
    error = errno;
    if (file) fclose(file);
    if (fd >= 0) close(fd);
    unlink(temporary);
    free(temporary);
    errno = error;
    return installed;
}

static struct result supervise(char **command, const char *label, double timeout) {
    struct result result = {.raw = -1, .code = 1};
    struct sigaction action = {.sa_handler = interrupt};
    pid_t parent = getppid(), owner = getpid();
    sigset_t signals;
    sigemptyset(&signals);
    sigaddset(&signals, SIGINT);
    sigaddset(&signals, SIGTERM);
    sigemptyset(&action.sa_mask);
    if (prctl(PR_SET_CHILD_SUBREAPER, 1) != 0 ||
        sigaction(SIGINT, &action, NULL) != 0 || sigaction(SIGTERM, &action, NULL) != 0 ||
        sigprocmask(SIG_UNBLOCK, &signals, NULL) != 0 || prctl(PR_SET_PDEATHSIG, SIGTERM) != 0) {
        perror("initialize child supervision");
        result.cleanup_error = true;
        return result;
    }
    if (getppid() != parent) interrupted = SIGTERM;
    double started = now(), terminate_at = 0;
    pid_t leader = fork();
    if (leader < 0) {
        perror("fork");
        result.cleanup_error = true;
        return result;
    }
    if (leader == 0) {
        signal(SIGINT, SIG_DFL);
        signal(SIGTERM, SIG_DFL);
        if (prctl(PR_SET_PDEATHSIG, SIGKILL) != 0 || getppid() != owner) _exit(126);
        if (setsid() < 0) {
            perror("setsid");
            _exit(126);
        }
        execvp(command[0], command);
        int failure = errno;
        perror(command[0]);
        _exit(failure == ENOENT ? 127 : 126);
    }
    bool exited = false;
    struct signaled *sent = NULL;
    for (;;) {
        int status;
        pid_t child = waitpid(-1, &status, WNOHANG);
        if (child == leader) {
            exited = true;
            result.raw = WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
        }
        if (child > 0) continue;
        if (child < 0) {
            if (errno == EINTR) continue;
            if (errno != ECHILD) {
                perror("waitpid");
                result.cleanup_error = true;
            }
            break;
        }

        double time = now();
        if (!terminate_at) {
            result.timed_out = !interrupted && !exited && timeout && time - started >= timeout;
            result.orphaned = !interrupted && !result.timed_out && exited;
            if (result.timed_out)
                fprintf(stderr, "%s: exceeded %gs. Terminating.\n", label, timeout);
            if (result.orphaned)
                fprintf(stderr, "%s: exited with live descendants. Terminating them.\n", label);
            if (result.timed_out || result.orphaned || interrupted) terminate_at = time + 15.0;
        }
        if (terminate_at) {
            int signum = time >= terminate_at ? SIGKILL : SIGTERM;
            if (signal_children(exited ? -1 : leader, signum, &sent) != 0) result.cleanup_error = true;
        }
        struct timespec interval = {.tv_nsec = 10000000};
        nanosleep(&interval, NULL);
    }
    while (sent) {
        struct signaled *entry = sent;
        sent = sent->next;
        free(entry);
    }

    result.seconds = now() - started;
    if (interrupted) result.code = 130;
    else if (result.timed_out) result.code = 124;
    else if (!result.orphaned && !result.cleanup_error && exited)
        result.code = result.raw >= 0 ? result.raw : 128 - result.raw;
    return result;
}

int main(int argc, char **argv) {
    int index = 1;
    double timeout = 0;
    const char *reports = NULL;
    bool split_codegen = false;
    const char *jobserver = NULL;
    if (argc == 2 && strcmp(argv[1], "--version") == 0) {
        puts("purelib-supervise-v1");
        return 0;
    }
    while (index + 1 < argc) {
        if (strcmp(argv[index], "--timeout") == 0 && valid_timeout(argv[index + 1], &timeout)) {
            index += 2;
        } else if (strcmp(argv[index], "--module") == 0 && !reports) {
            reports = argv[index + 1];
            index += 2;
        } else if (strcmp(argv[index], "--leanir") == 0 && !reports) {
            reports = argv[index + 1];
            split_codegen = true;
            index += 2;
        } else if (strcmp(argv[index], "--jobserver") == 0 && !jobserver) {
            jobserver = argv[index + 1];
            index += 2;
        } else break;
    }
    if (index + 1 >= argc || strcmp(argv[index], "--") != 0 || (split_codegen && argc - index != 5)) {
        fputs("usage: supervise [--timeout SECONDS] [--module REPORT_DIR | --leanir REPORT_DIR] [--jobserver FIFO] -- COMMAND...\n", stderr);
        return 2;
    }
    char **command = argv + index + 1;
    const char *label = command[0];
    if (reports) {
        const char *seconds = getenv("CCL_MODULE_TIMEOUT_SECONDS");
        if (seconds && !valid_timeout(seconds, &timeout)) {
            fputs("CCL_MODULE_TIMEOUT_SECONDS must be a finite number in (0, 300]\n", stderr);
            return 2;
        }
        if (!timeout) timeout = 120;
        if (split_codegen) {
            /* Lake's positional code-generation action inherits its thread settings. */
            label = command[1];
        } else {
            for (size_t arg = 1; command[arg]; ++arg) {
                size_t size = strlen(command[arg]);
                if (size > 5 && command[arg][0] != '-' && strcmp(command[arg] + size - 5, ".lean") == 0) {
                    label = command[arg];
                    break;
                }
            }
            const char *threads = getenv("PURELIB_COMPILER_THREADS");
            if (setenv("LEAN_NUM_THREADS", threads ? threads : "1", 1) != 0) {
                perror("set compiler threads");
                return 1;
            }
        }
    }
    int js_fd = -1;
    unsigned char js_token = '+';
    bool js_held = false;
    if (jobserver) {
        js_fd = open(jobserver, O_RDWR | O_CLOEXEC);
        if (js_fd < 0) {
            perror("open jobserver fifo");
            return 1;
        }
        for (;;) {
            ssize_t got = read(js_fd, &js_token, 1);
            if (got == 1) {
                js_held = true;
                break;
            }
            if (got == 0) break;
            if (errno == EINTR) continue;
            perror("read jobserver token");
            close(js_fd);
            return 1;
        }
    }
    struct result result = supervise(command, label, timeout);
    if (js_held) {
        while (write(js_fd, &js_token, 1) < 0 && errno == EINTR) {}
    }
    if (js_fd >= 0) close(js_fd);
    if (reports) {
        if (!publish(reports, label, command, timeout, result)) {
            perror("publish module watchdog receipt");
            return 1;
        }
    }
    return result.code;
}
