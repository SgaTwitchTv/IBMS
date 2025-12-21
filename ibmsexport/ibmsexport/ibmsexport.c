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
#include <ctype.h>
#include <time.h>


#define ERR(msg) do { perror(msg); fprintf(stderr, "%s:%d\n", __FILE__, __LINE__); exit(EXIT_FAILURE); } while(0)
#define EVENT_SIZE  (sizeof(struct inotify_event))
#define BUF_LEN     (1024 * (EVENT_SIZE + 16))
#define MASKS (IN_CLOSE_WRITE | IN_CREATE | IN_DELETE | IN_DELETE_SELF | IN_MODIFY | IN_MOVE | IN_ATTRIB)


/////////////////////////// SHA-256 ///////////////////////////
typedef struct
{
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


static void sha256_transform(sha256_context* ctx, const uint8_t data[64])
{
    uint32_t a, b, c, d, e, f, g, h, i, t1, t2, m[64];
    for (i = 0; i < 16; ++i)
    {
        m[i] = (data[i * 4] << 24) | (data[i * 4 + 1] << 16) | (data[i * 4 + 2] << 8) | data[i * 4 + 3];
    }
    for (; i < 64; ++i)
    {
        m[i] = SIG1(m[i - 2]) + m[i - 7] + SIG0(m[i - 15]) + m[i - 16];
    }


    a = ctx->state[0]; b = ctx->state[1]; c = ctx->state[2]; d = ctx->state[3];
    e = ctx->state[4]; f = ctx->state[5]; g = ctx->state[6]; h = ctx->state[7];


    for (i = 0; i < 64; ++i)
    {
        t1 = h + EP1(e) + CH(e, f, g) + K256[i] + m[i];
        t2 = EP0(a) + MAJ(a, b, c);
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }


    ctx->state[0] += a; ctx->state[1] += b; ctx->state[2] += c; ctx->state[3] += d;
    ctx->state[4] += e; ctx->state[5] += f; ctx->state[6] += g; ctx->state[7] += h;
}


void sha256_init(sha256_context* ctx)
{
    ctx->state[0] = 0x6a09e667; ctx->state[1] = 0xbb67ae85;
    ctx->state[2] = 0x3c6ef372; ctx->state[3] = 0xa54ff53a;
    ctx->state[4] = 0x510e527f; ctx->state[5] = 0x9b05688c;
    ctx->state[6] = 0x1f83d9ab; ctx->state[7] = 0x5be0cd19;
    ctx->count = 0;
}


void sha256_update(sha256_context* ctx, const uint8_t* data, size_t len) {
    size_t i = ctx->count & 63;
    ctx->count += len;
    if (i + len >= 64)
    {
        if (i)
        {
            size_t fill = 64 - i;
            memcpy(ctx->buffer + i, data, fill);
            sha256_transform(ctx, ctx->buffer);
            data += fill; len -= fill;
        }
        while (len >= 64)
        {
            sha256_transform(ctx, data);
            data += 64; len -= 64;
        }
        i = 0;
    }
    if (len)
    {
        memcpy(ctx->buffer + i, data, len);
    }
}


void sha256_final(sha256_context* ctx, uint8_t hash[32])
{
    uint64_t bits = ctx->count << 3;
    size_t i = ctx->count & 63;
    ctx->buffer[i++] = 0x80;
    if (i > 56)
    {
        memset(ctx->buffer + i, 0, 64 - i);
        sha256_transform(ctx, ctx->buffer);
        i = 0;
    }
    memset(ctx->buffer + i, 0, 56 - i);
    for (int j = 7; j >= 0; j--)
    {
        ctx->buffer[56 + (7 - j)] = bits >> (j * 8);
    }
    sha256_transform(ctx, ctx->buffer);
    for (i = 0; i < 8; i++)
    {
        hash[i * 4] = ctx->state[i] >> 24;
        hash[i * 4 + 1] = ctx->state[i] >> 16;
        hash[i * 4 + 2] = ctx->state[i] >> 8;
        hash[i * 4 + 3] = ctx->state[i];
    }
}


int file_sha256(const char* path, uint8_t hash[32])
{
    sha256_context ctx;
    sha256_init(&ctx);
    int fd = open(path, O_RDONLY);
    if (fd < 0)
    {
        return -1;
    }
    uint8_t buf[8192];
    ssize_t n;
    while ((n = read(fd, buf, sizeof(buf))) > 0)
    {
        sha256_update(&ctx, buf, n);
    }
    close(fd);
    if (n < 0)
    {
        return -1;
    }
    sha256_final(&ctx, hash);


    return 0;
}


/////////////////////////// Data structures ///////////////////////////
typedef struct
{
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


void sig_handler(int sig)
{
    interrupted = 1;
}


/* Dynamic array helpers */
void ensure_backup_capacity(int needed)
{
    if (needed <= backup_capacity)
    {
        return;
    }
    int new_cap = backup_capacity ? backup_capacity * 2 : 4;
    while (new_cap < needed)
    {
        new_cap *= 2;
    }
    backups = realloc(backups, new_cap * sizeof(BackupEntry));
    if (!backups)
    {
        ERR("realloc backups");
    }
    for (int i = backup_capacity; i < new_cap; i++)
    {
        backups[i].targets = NULL;
        backups[i].pids = NULL;
        backups[i].target_count = 0;
        backups[i].target_capacity = 0;
        backups[i].source[0] = '\0';
    }
    backup_capacity = new_cap;
}


void ensure_target_capacity(BackupEntry* e, int needed)
{
    if (needed <= e->target_capacity)
    {
        return;
    }
    int new_cap = e->target_capacity ? e->target_capacity * 2 : 4;
    while (new_cap < needed)
    {
        new_cap *= 2;
    }
    e->targets = realloc(e->targets, new_cap * sizeof(char*));
    e->pids = realloc(e->pids, new_cap * sizeof(pid_t));
    if (!e->targets || !e->pids)
    {
        ERR("realloc targets");
    }
    for (int i = e->target_capacity; i < new_cap; i++)
    {
        e->targets[i] = NULL;
        e->pids[i] = 0;
    }
    e->target_capacity = new_cap;
}


/* Path utilities */
int is_subpath(const char* child, const char* parent)
{
    char rc[PATH_MAX], rp[PATH_MAX];
    if (!realpath(child, rc) || !realpath(parent, rp))
    {
        return 0;
    }
    size_t len = strlen(rp);
    if (len > 0 && rp[len - 1] != '/') {
        strcat(rp, "/");
        len++;
    }
    return strncmp(rc, rp, len) == 0;
}


int is_directory_empty(const char* path)
{
    DIR* d = opendir(path);
    if (!d)
    {
        return 0;
    }
    struct dirent* e;
    int empty = 1;
    while ((e = readdir(d)))
    {
        if (strcmp(e->d_name, ".") && strcmp(e->d_name, ".."))
        {
            empty = 0;
            break;
        }
    }
    closedir(d);
    return empty;
}


int find_backup_index(const char* source)
{
    char real_input[PATH_MAX];
    char* resolved = realpath(source, real_input);
    if (!resolved)
    {
        for (int i = 0; i < backup_count; i++)
        {
            if (strcmp(backups[i].source, source) == 0) return i;
        }
        return -1;
    }
    // Remove trailing slash if present
    size_t len = strlen(real_input);
    if (len > 1 && real_input[len - 1] == '/') {
        real_input[len - 1] = '\0';
    }
    for (int i = 0; i < backup_count; i++)
    {
        char real_stored[PATH_MAX];
        char* resolved_stored = realpath(backups[i].source, real_stored);
        if (resolved_stored) {
            len = strlen(real_stored);
            if (len > 1 && real_stored[len - 1] == '/') {
                real_stored[len - 1] = '\0';
            }
            if (strcmp(real_stored, real_input) == 0) return i;
        }
        else if (strcmp(backups[i].source, real_input) == 0)
        {
            return i;
        }
    }
    return -1;
}


int files_identical(const char* a, const char* b)
{
    struct stat sa, sb;
    if (lstat(a, &sa) || lstat(b, &sb))
    {
        return 0;
    }
    if (sa.st_size != sb.st_size || !S_ISREG(sa.st_mode) || !S_ISREG(sb.st_mode))
    {
        return 0;
    }
    uint8_t ha[32], hb[32];
    if (file_sha256(a, ha) || file_sha256(b, hb))
    {
        return 0;
    }


    return memcmp(ha, hb, 32) == 0;
}


int symlinks_identical(const char* a, const char* b)
{
    char ta[PATH_MAX], tb[PATH_MAX];
    ssize_t la = readlink(a, ta, sizeof(ta) - 1);
    ssize_t lb = readlink(b, tb, sizeof(tb) - 1);
    if (la < 0 || lb < 0 || la != lb) return 0;
    ta[la] = '\0';
    tb[lb] = '\0';
    return strcmp(ta, tb) == 0;
}


char* path_join(const char* a, const char* b)
{
    char* res = malloc(PATH_MAX);
    if (!res) ERR("malloc");
    snprintf(res, PATH_MAX, "%s/%s", a, b);
    return res;
}


int mkdir_p(const char* path)
{
    char tmp[PATH_MAX];
    strncpy(tmp, path, sizeof(tmp));
    char* p = tmp + 1; // skip root /
    while (*p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) && errno != EEXIST) return -1;
            *p = '/';
        }
        p++;
    }
    if (mkdir(tmp, 0755) && errno != EEXIST) return -1;
    return 0;
}


char* adjust_link_target(const char* base_src, const char* base_dst, const char* link_src, const char* orig_target)
{
    if (orig_target[0] != '/') return strdup(orig_target);
    char real_target[PATH_MAX];
    if (!realpath(link_src, real_target)) return strdup(orig_target); // if can't resolve, copy as is
    char real_base_src[PATH_MAX];
    if (!realpath(base_src, real_base_src)) return strdup(orig_target);
    if (!is_subpath(real_target, real_base_src)) return strdup(orig_target);


    size_t len = strlen(real_base_src);
    char* rel = real_target + len;
    if (*rel == '/') rel++;
    char* new_target = path_join(base_dst, rel);
    return new_target;
}


int copy_file(const char* src, const char* dst)
{
    int fdi = open(src, O_RDONLY);
    if (fdi < 0) return -1;
    struct stat st;
    fstat(fdi, &st);
    int fdo = open(dst, O_WRONLY | O_CREAT | O_TRUNC, st.st_mode);
    if (fdo < 0) { close(fdi); return -1; }
    char buf[8192];
    ssize_t n;
    while ((n = read(fdi, buf, sizeof(buf))) > 0) {
        if (write(fdo, buf, n) != n) { close(fdi); close(fdo); return -1; }
    }
    close(fdi);
    close(fdo);
    return 0;
}


int copy_symlink(const char* src, const char* dst, const char* base_src, const char* base_dst)
{
    char target[PATH_MAX];
    ssize_t len = readlink(src, target, sizeof(target) - 1);
    if (len < 0) return -1;
    target[len] = '\0';
    char* adj = adjust_link_target(base_src, base_dst, src, target);
    int ret = symlink(adj, dst);
    free(adj);
    return ret;
}


int copy_path(const char* src, const char* dst, const char* base_src, const char* base_dst, int is_restore)
{
    struct stat st;
    if (lstat(src, &st) < 0) return -1;
    if (S_ISDIR(st.st_mode)) {
        if (mkdir(dst, st.st_mode) < 0 && errno != EEXIST) return -1;
        DIR* d = opendir(src);
        if (!d) return -1;
        struct dirent* e;
        while ((e = readdir(d))) {
            if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
            char* ssub = path_join(src, e->d_name);
            char* dsub = path_join(dst, e->d_name);
            if (copy_path(ssub, dsub, base_src, base_dst, is_restore) < 0) {
                free(ssub); free(dsub); closedir(d); return -1;
            }
            free(ssub); free(dsub);
        }
        closedir(d);
    }
    else if (S_ISLNK(st.st_mode)) {
        struct stat dst_st;
        if (lstat(dst, &dst_st) == 0) {
            if (!S_ISLNK(dst_st.st_mode)) return -1; // type mismatch
            if (is_restore && symlinks_identical(src, dst)) return 0;
        }
        return copy_symlink(src, dst, base_src, base_dst);
    }
    else if (S_ISREG(st.st_mode)) {
        struct stat dst_st;
        if (lstat(dst, &dst_st) == 0) {
            if (!S_ISREG(dst_st.st_mode)) return -1; // type mismatch
            if (is_restore && files_identical(src, dst)) return 0;
        }
        return copy_file(src, dst);
    }
    return 0;
}


int remove_path(const char* path)
{
    struct stat st;
    if (lstat(path, &st) < 0) return -1;
    if (S_ISDIR(st.st_mode)) {
        DIR* d = opendir(path);
        if (!d) return -1;
        struct dirent* e;
        while ((e = readdir(d))) {
            if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
            char* sub = path_join(path, e->d_name);
            remove_path(sub);
            free(sub);
        }
        closedir(d);
        return rmdir(path);
    }
    else {
        return unlink(path);
    }
}


typedef struct Watch {
    int wd;
    char relpath[PATH_MAX];
    struct Watch* next;
} Watch;


Watch* add_watch_recursive(int ifd, const char* base, const char* rel, Watch* watches)
{
    char* full = rel[0] ? path_join(base, rel) : strdup(base);
    int wd = inotify_add_watch(ifd, full, MASKS);
    if (wd < 0) { free(full); return watches; }
    Watch* neww = malloc(sizeof(Watch));
    if (!neww) ERR("malloc watch");
    neww->wd = wd;
    strncpy(neww->relpath, rel, PATH_MAX);
    neww->next = watches;
    watches = neww;


    DIR* d = opendir(full);
    if (d) {
        struct dirent* e;
        while ((e = readdir(d))) {
            if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
            struct stat st;
            char* subfull = path_join(full, e->d_name);
            if (lstat(subfull, &st) == 0 && S_ISDIR(st.st_mode)) {
                char* subrel = path_join(rel, e->d_name);
                watches = add_watch_recursive(ifd, base, subrel, watches);
                free(subrel);
            }
            free(subfull);
        }
        closedir(d);
    }
    free(full);
    return watches;
}


char* get_rel_from_wd(Watch* watches, int wd)
{
    while (watches) {
        if (watches->wd == wd) return watches->relpath;
        watches = watches->next;
    }
    return NULL;
}


Watch* remove_watch(Watch* watches, int wd)
{
    Watch* prev = NULL;
    Watch* curr = watches;
    while (curr) {
        if (curr->wd == wd) {
            if (prev) prev->next = curr->next;
            else watches = curr->next;
            free(curr);
            return watches;
        }
        prev = curr;
        curr = curr->next;
    }
    return watches;
}


void free_watches(Watch* watches)
{
    while (watches) {
        Watch* next = watches->next;
        free(watches);
        watches = next;
    }
}


void handle_event(struct inotify_event* e, const char* src, const char* dst, int ifd, Watch** watches, int root_wd)
{
    if (e->mask & IN_IGNORED) return;


    char* rel = get_rel_from_wd(*watches, e->wd);
    if (!rel) return;
    char* src_sub = rel[0] ? path_join(src, rel) : strdup(src);
    char* dst_sub = rel[0] ? path_join(dst, rel) : strdup(dst);
    char* src_path = e->len ? path_join(src_sub, e->name) : strdup(src_sub);
    char* dst_path = e->len ? path_join(dst_sub, e->name) : strdup(dst_sub);


    if (e->mask & IN_DELETE_SELF) {
        if (e->wd == root_wd) {
            free(src_sub); free(dst_sub); free(src_path); free(dst_path);
            exit(0); // source deleted
        }
        *watches = remove_watch(*watches, e->wd);
    }


    if (e->mask & (IN_CREATE | IN_MOVED_TO)) {
        if (e->mask & IN_ISDIR) {
            if (mkdir(dst_path, 0755) < 0 && errno != EEXIST) goto cleanup;
            copy_path(src_path, dst_path, src, dst, 0);
            char* new_rel = rel[0] ? path_join(rel, e->name) : strdup(e->name);
            *watches = add_watch_recursive(ifd, src, new_rel, *watches);
            free(new_rel);
        }
        else {
            copy_path(src_path, dst_path, src, dst, 0);
        }
    }
    else if (e->mask & (IN_DELETE | IN_MOVED_FROM)) {
        remove_path(dst_path);
        if (e->mask & IN_ISDIR) {
            // Watch already removed by inotify
        }
    }
    else if (e->mask & (IN_CLOSE_WRITE | IN_MODIFY | IN_ATTRIB)) {
        copy_path(src_path, dst_path, src, dst, 0);
    }


cleanup:
    free(src_sub);
    free(dst_sub);
    free(src_path);
    free(dst_path);
}


void monitor_dir(const char* src, const char* dst)
{
    int ifd = inotify_init();
    if (ifd < 0) ERR("inotify_init");
    Watch* watches = NULL;
    watches = add_watch_recursive(ifd, src, "", watches);
    int root_wd = watches->wd; // assuming first is root


    char buf[BUF_LEN];
    while (!interrupted) {
        ssize_t len = read(ifd, buf, BUF_LEN);
        if (len < 0) {
            if (errno == EINTR) continue;
            ERR("read inotify");
        }
        char* ptr = buf;
        while (ptr < buf + len) {
            struct inotify_event* e = (struct inotify_event*)ptr;
            handle_event(e, src, dst, ifd, &watches, root_wd);
            ptr += EVENT_SIZE + e->len;
        }
    }
    close(ifd);
    free_watches(watches);
}


int find_target_index(BackupEntry* e, const char* target)
{
    char real_input[PATH_MAX];
    char* resolved = realpath(target, real_input);
    if (!resolved)
    {
        for (int i = 0; i < e->target_count; i++)
        {
            if (strcmp(e->targets[i], target) == 0) return i;
        }
        return -1;
    }
    size_t len = strlen(real_input);
    if (len > 1 && real_input[len - 1] == '/') {
        real_input[len - 1] = '\0';
    }
    for (int i = 0; i < e->target_count; i++)
    {
        char real_stored[PATH_MAX];
        char* resolved_stored = realpath(e->targets[i], real_stored);
        if (resolved_stored)
        {
            len = strlen(real_stored);
            if (len > 1 && real_stored[len - 1] == '/') {
                real_stored[len - 1] = '\0';
            }
            if (strcmp(real_stored, real_input) == 0) return i;
        }
        else if (strcmp(e->targets[i], real_input) == 0)
        {
            return i;
        }
    }
    return -1;
}


char** parse_line(char* line, int* argc)
{
    char** args = NULL;
    int cap = 0;
    *argc = 0;
    int in_quote = 0;
    char quote_char = 0;
    char* start = line;
    while (*line) {
        if (!in_quote && isspace(*line)) {
            if (start != line) {
                if (*argc >= cap) {
                    cap = cap ? cap * 2 : 8;
                    args = realloc(args, cap * sizeof(char*));
                    if (!args) ERR("realloc args");
                }
                args[*argc] = strndup(start, line - start);
                (*argc)++;
            }
            start = line + 1;
        }
        else if (*line == '"' || *line == '\'') {
            if (!in_quote) {
                in_quote = 1;
                quote_char = *line;
                start = line + 1;
            }
            else if (*line == quote_char) {
                in_quote = 0;
                if (start != line) {
                    if (*argc >= cap) {
                        cap = cap ? cap * 2 : 8;
                        args = realloc(args, cap * sizeof(char*));
                        if (!args) ERR("realloc args");
                    }
                    args[*argc] = strndup(start, line - start);
                    (*argc)++;
                }
                start = line + 1;
            }
        }
        line++;
    }
    if (start != line) {
        if (*argc >= cap) {
            cap = cap ? cap * 2 : 8;
            args = realloc(args, cap * sizeof(char*));
            if (!args) ERR("realloc args");
        }
        args[*argc] = strndup(start, line - start);
        (*argc)++;
    }
    return args;
}


void free_args(char** args, int argc)
{
    for (int i = 0; i < argc; i++) free(args[i]);
    free(args);
}


void cleanup_backups()
{
    for (int i = 0; i < backup_count; i++) {
        for (int j = 0; j < backups[i].target_count; j++) {
            kill(backups[i].pids[j], SIGTERM);
        }
    }
    // Wait with timeout
    time_t start_time = time(NULL);
    int all_reaped = 0;
    while (!all_reaped && difftime(time(NULL), start_time) < 5) { // 5 sec timeout
        all_reaped = 1;
        for (int i = 0; i < backup_count; i++) {
            for (int j = 0; j < backups[i].target_count; j++) {
                if (waitpid(backups[i].pids[j], NULL, WNOHANG) == 0) {
                    all_reaped = 0;
                }
            }
        }
        if (!all_reaped) usleep(100000); // 0.1 sec
    }
    if (!all_reaped) {
        // Kill with SIGKILL
        for (int i = 0; i < backup_count; i++) {
            for (int j = 0; j < backups[i].target_count; j++) {
                kill(backups[i].pids[j], SIGKILL);
            }
        }
        // Wait again
        for (int i = 0; i < backup_count; i++) {
            for (int j = 0; j < backups[i].target_count; j++) {
                waitpid(backups[i].pids[j], NULL, 0);
            }
        }
    }
    // Free memory
    for (int i = 0; i < backup_count; i++) {
        for (int j = 0; j < backups[i].target_count; j++) {
            free(backups[i].targets[j]);
        }
        free(backups[i].targets);
        free(backups[i].pids);
    }
    free(backups);
}


void handle_add(int argc, char** args)
{
    if (argc < 3) {
        printf("Usage: add <source> <target1> [target2 ...]\n");
        return;
    }
    char* source = args[1];
    struct stat st;
    if (stat(source, &st) < 0 || !S_ISDIR(st.st_mode)) {
        printf("Error: source must be an existing directory\n");
        return;
    }
    char real_src[PATH_MAX];
    if (!realpath(source, real_src)) {
        printf("Error: invalid source path\n");
        return;
    }
    size_t len = strlen(real_src);
    if (len > 1 && real_src[len - 1] == '/') {
        real_src[len - 1] = '\0';
    }


    int bi = find_backup_index(source);
    if (bi == -1) {
        ensure_backup_capacity(backup_count + 1);
        bi = backup_count++;
        strncpy(backups[bi].source, real_src, PATH_MAX);
    }
    BackupEntry* e = &backups[bi];


    for (int i = 2; i < argc; i++) {
        char* target = args[i];
        char real_tgt[PATH_MAX];
        char* resolved_tgt = realpath(target, real_tgt);
        if (!resolved_tgt) {
            // if not exist, will create
            char* dirn = strdup(target);
            char* base = basename(dirn);
            char* dir = dirname(dirn);
            if (!realpath(dir, real_tgt)) {
                printf("Error: invalid target %s\n", target);
                free(dirn);
                continue;
            }
            free(dirn);
            strcat(real_tgt, "/");
            strcat(real_tgt, base);
        }
        len = strlen(real_tgt);
        if (len > 1 && real_tgt[len - 1] == '/') {
            real_tgt[len - 1] = '\0';
        }
        if (is_subpath(real_tgt, real_src) || is_subpath(real_src, real_tgt)) {
            printf("Error: cannot backup directory inside itself: %s\n", target);
            continue;
        }
        if (find_target_index(e, target) >= 0) {
            printf("Error: duplicate backup for target %s\n", target);
            continue;
        }
        if (access(target, F_OK) == 0) {
            if (stat(target, &st) < 0 || !S_ISDIR(st.st_mode) || !is_directory_empty(target)) {
                printf("Error: target %s exists but is not empty\n", target);
                continue;
            }
        }
        else {
            if (mkdir_p(target) < 0) {
                printf("Error: cannot create target %s\n", target);
                continue;
            }
        }


        pid_t pid = fork();
        if (pid < 0) ERR("fork");
        if (pid == 0) {
            // child
            if (copy_path(source, target, source, target, 0) < 0) {
                printf("Error: initial copy failed for %s to %s\n", source, target);
                exit(1);
            }
            monitor_dir(source, target);
            exit(0);
        }
        else {
            // parent
            ensure_target_capacity(e, e->target_count + 1);
            e->targets[e->target_count] = strdup(target);
            e->pids[e->target_count] = pid;
            e->target_count++;
        }
    }
}


void handle_end(int argc, char** args)
{
    if (argc < 3) {
        printf("Usage: end <source> <target1> [target2 ...]\n");
        return;
    }
    char* source = args[1];
    int bi = find_backup_index(source);
    if (bi < 0) {
        printf("Error: no backup for source %s\n", source);
        return;
    }
    BackupEntry* e = &backups[bi];


    for (int i = 2; i < argc; i++) {
        char* target = args[i];
        int ti = find_target_index(e, target);
        if (ti < 0) {
            printf("Error: no target %s for source %s\n", target, source);
            continue;
        }
        kill(e->pids[ti], SIGTERM);
        waitpid(e->pids[ti], NULL, 0);
        free(e->targets[ti]);
        // shift
        for (int j = ti; j < e->target_count - 1; j++) {
            e->targets[j] = e->targets[j + 1];
            e->pids[j] = e->pids[j + 1];
        }
        e->target_count--;
    }
    if (e->target_count == 0) {
        // remove entry
        for (int j = bi; j < backup_count - 1; j++) {
            backups[j] = backups[j + 1];
        }
        backup_count--;
    }
}


void handle_list()
{
    for (int i = 0; i < backup_count; i++) {
        printf("Source: %s\n", backups[i].source);
        for (int j = 0; j < backups[i].target_count; j++) {
            printf("  Target: %s\n", backups[i].targets[j]);
        }
    }
}


void handle_restore(int argc, char** args)
{
    if (argc != 3) {
        printf("Usage: restore <source> <target>\n");
        return;
    }
    char* source = args[1];
    char* target = args[2];
    struct stat st;
    if (stat(source, &st) < 0 || !S_ISDIR(st.st_mode)) {
        printf("Error: source must be a directory\n");
        return;
    }
    if (stat(target, &st) < 0 || !S_ISDIR(st.st_mode)) {
        printf("Error: target must be a directory\n");
        return;
    }


    // Copy from target to source, only changed
    if (copy_path(target, source, target, source, 1) < 0) {
        printf("Error: restore copy failed\n");
        return;
    }


    // Delete extras in source not in target
    DIR* d = opendir(source);
    if (!d) {
        printf("Error: open source\n");
        return;
    }
    struct dirent* e;
    while ((e = readdir(d))) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
        char* ssub = path_join(source, e->d_name);
        char* tsub = path_join(target, e->d_name);
        if (access(tsub, F_OK) != 0) {
            remove_path(ssub);
        }
        free(ssub);
        free(tsub);
    }
    closedir(d);
}


int main()
{
    struct sigaction sa;
    sa.sa_handler = sig_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0; // No SA_RESTART to ensure system calls are interrupted
    if (sigaction(SIGINT, &sa, NULL) < 0) ERR("sigaction SIGINT");
    if (sigaction(SIGTERM, &sa, NULL) < 0) ERR("sigaction SIGTERM");


    // Ignore other signals
    struct sigaction sa_ign;
    sa_ign.sa_handler = SIG_IGN;
    sigemptyset(&sa_ign.sa_mask);
    sa_ign.sa_flags = 0;
    for (int sig = 1; sig < 64; sig++) {
        if (sig == SIGINT || sig == SIGTERM) continue;
        sigaction(sig, &sa_ign, NULL);
    }


    atexit(cleanup_backups);


    printf("Available commands:\n");
    printf("add <source path> <target path> [...]\n");
    printf("end <source path> <target path> [...]\n");
    printf("list\n");
    printf("restore <source path> <target path>\n");
    printf("exit\n");


    char line[4096];
    while (!interrupted) {
        printf("> ");
        fflush(stdout);
        if (!fgets(line, sizeof(line), stdin)) {
            interrupted = 1;
            break;
        }
        if (interrupted) break;
        int argc;
        char** args = parse_line(line, &argc);
        if (argc == 0) {
            free_args(args, argc);
            continue;
        }
        char* cmd = args[0];
        if (strcmp(cmd, "add") == 0) {
            handle_add(argc, args);
        }
        else if (strcmp(cmd, "end") == 0) {
            handle_end(argc, args);
        }
        else if (strcmp(cmd, "list") == 0) {
            handle_list();
        }
        else if (strcmp(cmd, "restore") == 0) {
            handle_restore(argc, args);
        }
        else if (strcmp(cmd, "exit") == 0) {
            free_args(args, argc);
            break;
        }
        else {
            printf("Unknown command: %s\n", cmd);
        }
        free_args(args, argc);
    }


    printf("Goodbye!\n");


    // cleanup called by atexit
    return 0;
}
