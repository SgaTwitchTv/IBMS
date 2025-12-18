#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/inotify.h>
#include <sys/stat.h>
#include <dirent.h>
#include <fcntl.h>
#include <signal.h>
#include <limits.h>
#include <libgen.h>

#define ERR(msg) do { perror(msg); fprintf(stderr, "%s:%d\n", __FILE__, __LINE__); exit(EXIT_FAILURE); } while(0)

#define EVENT_SIZE  (sizeof(struct inotify_event))
#define BUF_LEN     (1024 * (EVENT_SIZE + 16))

/* ---------- Pure-C SHA-256 implementation (public domain) ---------- */
typedef struct {
    uint32_t state[8];
    uint64_t count;
    uint8_t buffer[64];
} sha256_context;

static const uint32_t K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

#define ROTR(x,n) (((x)>>(n))|((x)<<(32-(n))))
#define CH(x,y,z) (((x)&(y))^(~(x)&(z)))
#define MAJ(x,y,z) (((x)&(y))^((x)&(z))^((y)&(z)))
#define EP0(x) (ROTR(x,2)^ROTR(x,13)^ROTR(x,22))
#define EP1(x) (ROTR(x,6)^ROTR(x,11)^ROTR(x,25))
#define SIG0(x) (ROTR(x,7)^ROTR(x,18)^((x)>>3))
#define SIG1(x) (ROTR(x,17)^ROTR(x,19)^((x)>>10))

static void sha256_transform(sha256_context* ctx, const uint8_t data[64]) {
    uint32_t a, b, c, d, e, f, g, h, i, t1, t2, m[64];
    for (i = 0; i < 16; ++i) {
        m[i] = (data[i * 4] << 24) | (data[i * 4 + 1] << 16) | (data[i * 4 + 2] << 8) | data[i * 4 + 3];
    }
    for (; i < 64; ++i)
        m[i] = SIG1(m[i - 2]) + m[i - 7] + SIG0(m[i - 15]) + m[i - 16];

    a = ctx->state[0]; b = ctx->state[1]; c = ctx->state[2]; d = ctx->state[3];
    e = ctx->state[4]; f = ctx->state[5]; g = ctx->state[6]; h = ctx->state[7];

    for (i = 0; i < 64; ++i) {
        t1 = h + EP1(e) + CH(e, f, g) + K256[i] + m[i];
        t2 = EP0(a) + MAJ(a, b, c);
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }

    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}

void sha256_init(sha256_context* ctx) {
    ctx->state[0] = 0x6a09e667; ctx->state[1] = 0xbb67ae85;
    ctx->state[2] = 0x3c6ef372; ctx->state[3] = 0xa54ff53a;
    ctx->state[4] = 0x510e527f; ctx->state[5] = 0x9b05688c;
    ctx->state[6] = 0x1f83d9ab; ctx->state[7] = 0x5be0cd19;
    ctx->count = 0;
}

void sha256_update(sha256_context* ctx, const uint8_t* data, size_t len) {
    size_t i = ctx->count & 63;
    ctx->count += len;
    if (i + len >= 64) {
        if (i) {
            size_t fill = 64 - i;
            memcpy(ctx->buffer + i, data, fill);
            sha256_transform(ctx, ctx->buffer);
            data += fill; len -= fill;
        }
        while (len >= 64) {
            sha256_transform(ctx, data);
            data += 64; len -= 64;
        }
        i = 0;
    }
    if (len) memcpy(ctx->buffer + i, data, len);
}

void sha256_final(sha256_context* ctx, uint8_t hash[32]) {
    uint64_t bits = ctx->count << 3;
    size_t i = ctx->count & 63;
    ctx->buffer[i++] = 0x80;
    if (i > 56) {
        memset(ctx->buffer + i, 0, 64 - i);
        sha256_transform(ctx, ctx->buffer);
        i = 0;
    }
    memset(ctx->buffer + i, 0, 56 - i);
    for (int j = 7; j >= 0; j--) ctx->buffer[56 + (7 - j)] = bits >> (j * 8);
    sha256_transform(ctx, ctx->buffer);
    for (i = 0; i < 8; i++) {
        hash[i * 4] = ctx->state[i] >> 24;
        hash[i * 4 + 1] = ctx->state[i] >> 16;
        hash[i * 4 + 2] = ctx->state[i] >> 8;
        hash[i * 4 + 3] = ctx->state[i];
    }
}

int file_sha256(const char* path, uint8_t hash[32]) {
    sha256_context ctx;
    sha256_init(&ctx);
    int fd = open(path, O_RDONLY);
    if (fd < 0) return -1;
    uint8_t buf[8192];
    ssize_t n;
    while ((n = read(fd, buf, sizeof(buf))) > 0)
        sha256_update(&ctx, buf, n);
    close(fd);
    if (n < 0) return -1;
    sha256_final(&ctx, hash);
    return 0;
}

/* ---------- Data structures ---------- */
typedef struct {
    char source[PATH_MAX];
    char** targets;
    pid_t* pids;
    int target_count;
    int target_capacity;
} BackupEntry;

BackupEntry* backups = NULL;
int backup_count = 0;
int backup_capacity = 0;

volatile sig_atomic_t interrupted = 0;

void sig_handler(int sig) { interrupted = 1; }

/* Dynamic array helpers */
void ensure_backup_capacity(int needed) {
    if (needed <= backup_capacity) return;
    int new_cap = backup_capacity ? backup_capacity * 2 : 4;
    while (new_cap < needed) new_cap *= 2;
    backups = realloc(backups, new_cap * sizeof(BackupEntry));
    if (!backups) ERR("realloc backups");
    for (int i = backup_capacity; i < new_cap; i++) {
        backups[i].targets = NULL;
        backups[i].pids = NULL;
        backups[i].target_count = 0;
        backups[i].target_capacity = 0;
    }
    backup_capacity = new_cap;
}

void ensure_target_capacity(BackupEntry* e, int needed) {
    if (needed <= e->target_capacity) return;
    int new_cap = e->target_capacity ? e->target_capacity * 2 : 4;
    while (new_cap < needed) new_cap *= 2;
    e->targets = realloc(e->targets, new_cap * sizeof(char*));
    e->pids = realloc(e->pids, new_cap * sizeof(pid_t));
    if (!e->targets || !e->pids) ERR("realloc targets");
    for (int i = e->target_capacity; i < new_cap; i++) e->targets[i] = NULL;
    e->target_capacity = new_cap;
}

/* Path utilities */
int is_subpath(const char* child, const char* parent) {
    char rc[PATH_MAX], rp[PATH_MAX];
    if (!realpath(child, rc) || !realpath(parent, rp)) return 0;
    size_t len = strlen(rp);
    return strncmp(rc, rp, len) == 0 && (rc[len] == '/' || rc[len] == '\0');
}

int is_directory_empty(const char* path) {
    DIR* d = opendir(path);
    if (!d) return 0;
    struct dirent* e;
    while ((e = readdir(d))) {
        if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) {
            closedir(d);
            return 0;
        }
    }
    closedir(d);
    return 1;
}

int find_backup_index(const char* source) {
    char real[PATH_MAX];
    if (!realpath(source, real)) return -1;
    for (int i = 0; i < backup_count; i++)
        if (strcmp(backups[i].source, real) == 0) return i;
    return -1;
}

int files_identical(const char* a, const char* b) {
    struct stat sa, sb;
    if (stat(a, &sa) || stat(b, &sb)) return 0;
    if (sa.st_size != sb.st_size) return 0;
    uint8_t ha[32], hb[32];
    if (file_sha256(a, ha) || file_sha256(b, hb)) return 0;
    return memcmp(ha, hb, 32) == 0;
}

/* Copy with symlink handling */
void copy_path(const char* src, const char* dst, const char* src_root, const char* dst_root) {
    struct stat st;
    if (lstat(src, &st)) return;

    if (S_ISLNK(st.st_mode)) {
        char target[PATH_MAX];
        ssize_t len = readlink(src, target, sizeof(target) - 1);
        if (len < 0) return;
        target[len] = '\0';
        unlink(dst);
        if (target[0] == '/' && strncmp(target, src_root, strlen(src_root)) == 0) {
            char newt[PATH_MAX];
            snprintf(newt, PATH_MAX, "%s%s", dst_root, target + strlen(src_root));
            symlink(newt, dst);
        }
        else {
            symlink(target, dst);
        }
    }
    else if (S_ISDIR(st.st_mode)) {
        mkdir(dst, st.st_mode);
        DIR* d = opendir(src);
        if (!d) return;
        struct dirent* e;
        while ((e = readdir(d))) {
            if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
            char s[PATH_MAX], de[PATH_MAX];
            snprintf(s, PATH_MAX, "%s/%s", src, e->d_name);
            snprintf(de, PATH_MAX, "%s/%s", dst, e->d_name);
            copy_path(s, de, src_root, dst_root);
        }
        closedir(d);
    }
    else if (S_ISREG(st.st_mode)) {
        int in = open(src, O_RDONLY);
        if (in < 0) return;
        int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, st.st_mode);
        if (out < 0) { close(in); return; }
        char buf[8192];
        ssize_t n;
        while ((n = read(in, buf, sizeof(buf))) > 0) write(out, buf, n);
        close(in); close(out);
    }
}

/* Restore (target -> source) */
void restore_path(const char* backup, const char* source, const char* backup_root, const char* source_root) {
    struct stat st;
    if (lstat(backup, &st)) {
        // Delete in source if exists
        if (!lstat(source, &st)) {
            if (S_ISDIR(st.st_mode)) rmdir(source);
            else unlink(source);
        }
        return;
    }

    if (S_ISLNK(st.st_mode)) {
        char target[PATH_MAX];
        ssize_t len = readlink(backup, target, sizeof(target) - 1);
        if (len < 0) return;
        target[len] = '\0';
        unlink(source);
        if (target[0] == '/' && strncmp(target, backup_root, strlen(backup_root)) == 0) {
            char newt[PATH_MAX];
            snprintf(newt, PATH_MAX, "%s%s", source_root, target + strlen(backup_root));
            symlink(newt, source);
        }
        else {
            symlink(target, source);
        }
    }
    else if (S_ISDIR(st.st_mode)) {
        mkdir(source, st.st_mode);
        DIR* d = opendir(backup);
        if (!d) return;
        struct dirent* e;
        while ((e = readdir(d))) {
            if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
            char b[PATH_MAX], s[PATH_MAX];
            snprintf(b, PATH_MAX, "%s/%s", backup, e->d_name);
            snprintf(s, PATH_MAX, "%s/%s", source, e->d_name);
            restore_path(b, s, backup_root, source_root);
        }
        closedir(d);
    }
    else if (S_ISREG(st.st_mode)) {
        if (access(source, F_OK) == 0 && files_identical(backup, source)) return;
        copy_path(backup, source, backup_root, source_root);
    }
}

/* Inotify monitoring in child process */
void monitor(const char* source, const char* target) {
    int fd = inotify_init();
    if (fd < 0) ERR("inotify_init");

    void add_watches(const char* path) {
        inotify_add_watch(fd, path, IN_CREATE | IN_DELETE | IN_MODIFY | IN_MOVED_FROM | IN_MOVED_TO | IN_ATTRIB);
        DIR* d = opendir(path);
        if (!d) return;
        struct dirent* e;
        while ((e = readdir(d))) {
            if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
            char full[PATH_MAX];
            snprintf(full, PATH_MAX, "%s/%s", path, e->d_name);
            struct stat st;
            if (lstat(full, &st) == 0 && S_ISDIR(st.st_mode))
                add_watches(full);
        }
        closedir(d);
    }
    add_watches(source);

    char buf[BUF_LEN];
    while (!interrupted) {
        ssize_t len = read(fd, buf, BUF_LEN);
        if (len <= 0) { if (interrupted) break; continue; }
        const struct inotify_event* ev;
        for (char* p = buf; p < buf + len; p += EVENT_SIZE + ev->len) {
            ev = (const struct inotify_event*)p;
            if (!ev->len) continue;
            char src[PATH_MAX], dst[PATH_MAX];
            snprintf(src, PATH_MAX, "%s/%s", source, ev->name);
            snprintf(dst, PATH_MAX, "%s/%s", target, ev->name);

            if (ev->mask & (IN_DELETE | IN_MOVED_FROM)) {
                unlink(dst);
                rmdir(dst);
            }
            else if (ev->mask & (IN_CREATE | IN_MOVED_TO | IN_MODIFY)) {
                struct stat st;
                if (lstat(src, &st) == 0) {
                    if (S_ISDIR(st.st_mode))
                        mkdir(dst, st.st_mode);
                    else
                        copy_path(src, dst, source, target);
                }
            }
        }
    }
    close(fd);
    exit(0);
}

/* Commands */
void add_command(const char* source, int tcount, char** targets) {
    char rsource[PATH_MAX];
    if (!realpath(source, rsource)) {
        printf("Error: Source does not exist: %s\n", source);
        return;
    }

    int idx = find_backup_index(source);
    if (idx == -1) {
        ensure_backup_capacity(backup_count + 1);
        idx = backup_count++;
        strncpy(backups[idx].source, rsource, PATH_MAX);
        backups[idx].source[PATH_MAX - 1] = '\0';
        backups[idx].target_count = 0;
        backups[idx].target_capacity = 0;
        backups[idx].targets = NULL;
        backups[idx].pids = NULL;
    }
    BackupEntry* e = &backups[idx];

    for (int i = 0; i < tcount; i++) {
        char rtarget[PATH_MAX];
        struct stat st;
        if (stat(targets[i], &st) && mkdir(targets[i], 0755))
            ERR("mkdir target");
        if (!realpath(targets[i], rtarget)) {
            printf("Error: Cannot resolve target: %s\n", targets[i]);
            continue;
        }

        if (is_subpath(rsource, rtarget) || is_subpath(rtarget, rsource)) {
            printf("Error: Cannot backup into itself: %s\n", targets[i]);
            continue;
        }

        for (int j = 0; j < e->target_count; j++)
            if (strcmp(e->targets[j], rtarget) == 0) {
                printf("Error: Backup already exists to: %s\n", targets[i]);
                goto next_target;
            }

        if (!is_directory_empty(rtarget)) {
            printf("Error: Target not empty: %s\n", targets[i]);
            continue;
        }

        printf("Creating initial backup: %s -> %s\n", rsource, rtarget);
        copy_path(rsource, rtarget, rsource, rtarget);

        pid_t pid = fork();
        if (pid < 0) ERR("fork");
        if (pid == 0) monitor(rsource, rtarget);

        ensure_target_capacity(e, e->target_count + 1);
        e->targets[e->target_count] = strdup(rtarget);
        e->pids[e->target_count] = pid;
        e->target_count++;

        printf("Monitoring active (PID %d)\n", pid);
    next_target:;
    }
}

void end_command(const char* source, int tcount, char** targets) {
    int idx = find_backup_index(source);
    if (idx == -1) { printf("No backup for source: %s\n", source); return; }

    BackupEntry* e = &backups[idx];
    if (tcount == 0) {
        for (int i = 0; i < e->target_count; i++) {
            kill(e->pids[i], SIGTERM);
            free(e->targets[i]);
        }
        free(e->targets); free(e->pids);
        for (int i = idx; i < backup_count - 1; i++) backups[i] = backups[i + 1];
        backup_count--;
        return;
    }

    for (int i = 0; i < tcount; i++) {
        char real[PATH_MAX];
        if (!realpath(targets[i], real)) continue;
        for (int j = 0; j < e->target_count; j++) {
            if (strcmp(e->targets[j], real) == 0) {
                kill(e->pids[j], SIGTERM);
                free(e->targets[j]);
                for (int k = j; k < e->target_count - 1; k++) {
                    e->targets[k] = e->targets[k + 1];
                    e->pids[k] = e->pids[k + 1];
                }
                e->target_count--;
                printf("Stopped backup to: %s\n", real);
                break;
            }
        }
    }

    if (e->target_count == 0) {
        free(e->targets); free(e->pids);
        for (int i = idx; i < backup_count - 1; i++) backups[i] = backups[i + 1];
        backup_count--;
    }
}

void list_command(void) {
    if (backup_count == 0) {
        printf("No active backups.\n");
        return;
    }
    for (int i = 0; i < backup_count; i++) {
        printf("Source: %s\n", backups[i].source);
        for (int j = 0; j < backups[i].target_count; j++)
            printf("  -> %s (PID %d)\n", backups[i].targets[j], backups[i].pids[j]);
    }
}

void restore_command(const char* source, const char* target) {
    char rsource[PATH_MAX], rtarget[PATH_MAX];
    if (!realpath(source, rsource) || !realpath(target, rtarget)) {
        printf("Error: Invalid path\n");
        return;
    }
    printf("Restoring %s <- %s (with hash optimization)\n", rsource, rtarget);
    restore_path(rtarget, rsource, rtarget, rsource);
    printf("Restore completed.\n");
}

void cleanup(void) {
    for (int i = 0; i < backup_count; i++) {
        for (int j = 0; j < backups[i].target_count; j++) {
            kill(backups[i].pids[j], SIGTERM);
            free(backups[i].targets[j]);
        }
        free(backups[i].targets);
        free(backups[i].pids);
    }
    free(backups);
}

/* Simple quote-aware parsing */
int parse_line(char* line, char** args) {
    int n = 0;
    char* p = line;
    while (*p) {
        while (*p == ' ' || *p == '\t') p++;
        if (!*p) break;
        if (*p == '"') {
            p++;
            args[n++] = p;
            while (*p && *p != '"') p++;
            if (*p == '"') *p++ = '\0';
        }
        else {
            args[n++] = p;
            while (*p && *p != ' ' && *p != '\t') p++;
            if (*p) *p++ = '\0';
        }
    }
    return n;
}

int main(void) {
    signal(SIGINT, sig_handler);
    signal(SIGTERM, sig_handler);
    atexit(cleanup);

    printf("=== Interactive Backup Management System ===\n");
    printf("Available commands:\n");
    printf("  add <source> <target1> [<target2> ...]\n");
    printf("  end <source> [<target1> ...]\n");
    printf("  list\n");
    printf("  restore <source> <target>\n");
    printf("  exit\n\n");

    char line[4096];
    char* args[64];

    while (!interrupted) {
        printf("> ");
        fflush(stdout);
        if (!fgets(line, sizeof(line), stdin)) break;
        line[strcspn(line, "\n")] = '\0';

        int n = parse_line(line, args);
        if (n == 0) continue;

        if (!strcmp(args[0], "add") && n >= 3)
            add_command(args[1], n - 2, args + 2);
        else if (!strcmp(args[0], "end") && n >= 2)
            end_command(args[1], n >= 3 ? n - 2 : 0, n >= 3 ? args + 2 : NULL);
        else if (!strcmp(args[0], "list"))
            list_command();
        else if (!strcmp(args[0], "restore") && n == 3)
            restore_command(args[1], args[2]);
        else if (!strcmp(args[0], "exit"))
            break;
        else
            printf("Unknown command\n");
    }

    printf("Goodbye!\n");
    return 0;
}


