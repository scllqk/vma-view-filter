/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * vma_view_filter.c — per-process /proc/<pid>/{maps,smaps,status} view normalizer.
 *
 * Reader-scoped equal-length rewrite on the seq_file output path:
 *   - show_map_vma  : single /proc/<pid>/maps line
 *   - show_smap     : /proc/<pid>/smaps header lines
 *   - proc_pid_status : task "Name:\t<comm>" lines
 *   - proc_task_name  : task comm output
 *
 * Line layout, line count and m->count are never changed: only bytes inside the
 * line are replaced with same-length content (padding spaces where needed).
 *
 * ctl0: <pid> = only that tgid sees the filtered view
 *       0     = every reader (for debugging)
 *       -1    = disabled (default)
 */

#include <compiler.h>
#include <hook.h>
#include <kpmodule.h>
#include <kputils.h>
#include <ksyms.h>
#include <ktypes.h>
#include <asm/current.h>
#include <asm/ptrace.h>
#include <linux/printk.h>
#include <linux/kernel.h>
#include <linux/string.h>
#include <linux/sched.h>
#include <linux/kallsyms.h>

KPM_NAME("vma_view_filter");
KPM_VERSION("1.0.18");
KPM_LICENSE("GPL v2");
KPM_AUTHOR("scllqk");
KPM_DESCRIPTION("per-process memory mapping view normalizer");

/* only the first four fields of seq_file (before struct mutex) are touched */
typedef struct vf_seq_head {
    char *buf;
    unsigned long size;
    unsigned long from;
    unsigned long count;
} vf_seq_head_t;

struct vf_fields {
    unsigned long addr, addr_len;
    unsigned long off, off_len;
    unsigned long dev, dev_len;
    unsigned long ino, ino_len;
    unsigned long path, path_len;
};

static int vf_hexv(char c);

static int target_tgid = -1;
static unsigned long vf_hits;
static char vf_guard_comm[16];
static int vf_guard_on;
static unsigned long vf_guard_hits;
static void *kf_sys_kill;
static void *kf_sys_tgkill;
static void *kf_sys_clone;
static unsigned long vf_clone_redirects;
static struct mm_struct *vf_stub_mm;
static unsigned long vf_stub_base;
static unsigned long vf_ret_stub;
static void (*kf_get_task_comm)(char *, unsigned long, void *);

static void *kf_show_map_vma;
static void *kf_show_smap;
static void *kf_proc_pid_status;
static void *kf_proc_task_name;
static void vf_kill_before(hook_fargs2_t *args, void *udata);
static void vf_capture_ld_base(const char *line, unsigned long len);
static void vf_tgkill_before(hook_fargs2_t *args, void *udata);
static int (*kf_task_pid_nr_ns)(void *task, int type, void *ns);

/* ---------- tiny string helpers (no libc calls inside kernel) ---------- */

static unsigned long vf_strlen(const char *s)
{
    unsigned long n = 0;
    while (s && s[n])
        n++;
    return n;
}

static const char *vf_find(const char *hay, unsigned long hlen,
                           const char *nd, unsigned int nlen)
{
    unsigned long i;
    if (nlen == 0 || hlen < nlen)
        return 0;
    for (i = 0; i + nlen <= hlen; i++) {
        unsigned int j;
        for (j = 0; j < nlen; j++) {
            if (hay[i + j] != nd[j])
                break;
        }
        if (j == nlen)
            return hay + i;
    }
    return 0;
}

static int vf_eq(const char *s, unsigned long len, const char *lit)
{
    unsigned long i, n = vf_strlen(lit);
    if (len != n)
        return 0;
    for (i = 0; i < n; i++) {
        if (s[i] != lit[i])
            return 0;
    }
    return 1;
}

static void vf_blank(char *p, unsigned long n)
{
    unsigned long i;
    for (i = 0; i < n; i++)
        p[i] = ' ';
}

static void vf_copy(char *dst, const char *src, unsigned long n)
{
    unsigned long i;
    for (i = 0; i < n; i++)
        dst[i] = src[i];
}

static int vf_parse_pid(const char *s)
{
    int neg = 0, v = 0, seen = 0;
    if (s == 0)
        return -1;
    while (*s == ' ' || *s == '\t')
        s++;
    if (*s == '-') {
        neg = 1;
        s++;
    }
    while (*s >= '0' && *s <= '9') {
        v = v * 10 + (*s - '0');
        seen = 1;
        s++;
    }
    if (!seen)
        return -1;
    return neg ? -v : v;
}

static int is_target_reader(void)
{
    if (target_tgid < 0)
        return 0;
    if (target_tgid == 0)
        return 1;
    if (kf_task_pid_nr_ns == 0)
        return 0;
    return kf_task_pid_nr_ns((void *)current, 1, 0) == target_tgid;
}

/* ---------- maps/smaps line handling ---------- */

static int vf_parse_fields(const char *line, unsigned long len,
                           struct vf_fields *f)
{
    unsigned long i = 0;
    int field = 0;

    f->addr = f->addr_len = 0;
    f->off = f->off_len = 0;
    f->dev = f->dev_len = 0;
    f->ino = f->ino_len = 0;
    f->path = f->path_len = 0;

    while (i < len) {
        unsigned long start, flen;

        while (i < len && line[i] == ' ')
            i++;
        if (i >= len)
            break;
        start = i;
        while (i < len && line[i] != ' ')
            i++;
        flen = i - start;
        if (field == 0) {
            f->addr = start;
            f->addr_len = flen;
        } else if (field == 2) {
            f->off = start;
            f->off_len = flen;
        } else if (field == 3) {
            f->dev = start;
            f->dev_len = flen;
        } else if (field == 4) {
            f->ino = start;
            f->ino_len = flen;
        } else if (field >= 5) {
            f->path = start;
            f->path_len = len - start;
            return 1;
        }
        field++;
    }
    return 0;
}

static int vf_all_zero(const char *p, unsigned long n)
{
    unsigned long i;
    for (i = 0; i < n; i++) {
        if (p[i] != '0')
            return 0;
    }
    return 1;
}

static int vf_hexv(char c);

/*
 * Clamp the disguised agent line's VMA end so (end - start) is consistent with
 * the real /system/lib64/libc++.so file size (762856 B on device). Otherwise
 * enhanced_find_string() computes end-start (~68MB for the agent memfd) against
 * a 745KB ELF, mprotects past EOF and faults in WebView's PROT_NONE guard.
 */
static void vf_clamp_agent_end(char *line, unsigned long len)
{
    unsigned long i = 0, start = 0, new_end;
    int w = 0, h, dash, ew = 0, k;
    char tmp[16];

    while (i < len && (h = vf_hexv(line[i])) >= 0 && w < 16) {
        start = (start << 4) | (unsigned long)h;
        i++; w++;
    }
    if (w == 0 || i >= len || line[i] != '-') return;
    dash = (int)i;
    i++;
    {
        unsigned long j = i;
        while (j < len && vf_hexv(line[j]) >= 0) { ew++; j++; }
    }
    if (ew <= 0 || ew > 16) return;
    new_end = start + 0xB0000UL; /* 720896 B < 762856 B, page-aligned */
    for (k = ew - 1; k >= 0; k--) {
        tmp[k] = "0123456789abcdef"[new_end & 0xfUL];
        new_end >>= 4;
    }
    if (new_end != 0) return; /* would change address width */
    vf_copy(line + dash + 1, tmp, (unsigned int)ew);
}

/*
 * Agent memfd line (the one carrying an ELF mapping of the agent itself):
 * keep proccloak 0.2.15's masquerade as a real system library mapping so
 * that path-based open/ELF probes resolve to a real, innocent file.
 */
static int vf_fake_agent_line(char *line, unsigned long len)
{
    static const char fake_path[] = "/system/lib64/libc++.so";
    struct vf_fields f;

    if (!vf_parse_fields(line, len, &f) || f.path_len == 0)
        return 0;

    vf_clamp_agent_end(line, len);

    vf_blank(line + f.path, f.path_len);
    if (f.path_len >= sizeof(fake_path) - 1)
        vf_copy(line + f.path, fake_path, sizeof(fake_path) - 1);

    if (f.off_len >= 8 && vf_all_zero(line + f.off, f.off_len))
        vf_copy(line + f.off, "00001000", 8);

    if (f.dev_len >= 5)
        vf_copy(line + f.dev, "fc:10", 5);

    if (f.path >= f.ino + 9) {
        vf_blank(line + f.ino, f.path - f.ino);
        vf_copy(line + f.ino, "22306369", 8);
    } else if (f.ino_len >= 8) {
        vf_blank(line + f.ino, f.ino_len);
        vf_copy(line + f.ino, "22306369", 8);
    }

    vf_hits++;
    return 1;
}

/*
 * Normalize a matched line to a plain anonymous mapping: path blanked,
 * offset 00000000, dev 00:00, inode 0.  The later big-anon-rx pass then
 * clamps any oversized executable region.
 */
static int vf_disguise_line(char *line, unsigned long len)
{
    struct vf_fields f;

    if (!vf_parse_fields(line, len, &f) || f.path_len == 0)
        return 0;

    vf_blank(line + f.path, f.path_len);
    if (f.off_len >= 8)
        vf_copy(line + f.off, "00000000", 8);
    if (f.dev_len >= 5)
        vf_copy(line + f.dev, "00:00", 5);
    if (f.ino_len > 0) {
        vf_blank(line + f.ino, f.ino_len);
        line[f.ino] = '0';
    }

    vf_hits++;
    return 1;
}

static int vf_hexv(char c)
{
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'f')
        return c - 'a' + 10;
    return -1;
}

/*
 * Anonymous r-xp mapping larger than 2MB: report start+0x100000 as the end
 * address so size-based memory scanners skip it. Address width is preserved.
 */
static int vf_fix_big_anon_rx(char *line, unsigned long len)
{
    static const char tail[] = " r-xp 00000000 00:00 0";
    unsigned long i = 0, start = 0, end = 0, k;
    int w, h;

    w = 0;
    while (i < len && (h = vf_hexv(line[i])) >= 0 && w < 16) {
        start = (start << 4) | (unsigned long)h;
        i++;
        w++;
    }
    if (w == 0 || i >= len || line[i] != '-')
        return 0;
    i++;
    w = 0;
    while (i < len && (h = vf_hexv(line[i])) >= 0 && w < 16) {
        end = (end << 4) | (unsigned long)h;
        i++;
        w++;
    }
    if (w == 0)
        return 0;
    if (i + sizeof(tail) - 1 > len)
        return 0;
    for (k = 0; k < sizeof(tail) - 1; k++) {
        if (line[i + k] != tail[k])
            return 0;
    }
    k = i + sizeof(tail) - 1;
    while (k < len && line[k] == ' ')
        k++;
    if (k != len)
        return 0;
    if (end <= start || end - start <= 0x200000UL)
        return 0;
    {
        unsigned long ne = start + 0x100000UL;
        char tmp[16];
        for (k = 0; k < (unsigned long)w; k++) {
            int d = (int)(ne & 0xF);
            tmp[w - 1 - k] = (char)(d < 10 ? ('0' + d) : ('a' + d - 10));
            ne >>= 4;
        }
        if (ne != 0)
            return 0;
        for (k = 0; k < (unsigned long)w; k++)
            line[i - (unsigned long)w + k] = tmp[k];
        vf_hits++;
        return 1;
    }
}

static void vf_maps_line(char *line, unsigned long len)
{
    static const char *const needles[] = {
        "frida", "substrate", "linjector", "gum-js-loop",
        "/data/local/", "/data/adb/",
    };
    unsigned int i;
    int hit = 0;

    for (i = 0; i < sizeof(needles) / sizeof(needles[0]); i++) {
        if (vf_find(line, len, needles[i], (unsigned int)vf_strlen(needles[i]))) {
            hit = 1;
            break;
        }
    }
    if (vf_find(line, len, "frida-agent", 11))
        vf_fake_agent_line(line, len);
    else if (hit)
        vf_disguise_line(line, len);
    vf_fix_big_anon_rx(line, len); /* keep VMA sizes <= 2MB for ELF math */
}

/* ---------- thread name hiding ---------- */

static const char *const thread_names[] = {
    "gmain", "gdbus", "gum-js-loop", "frida-gadget",
};

static int vf_is_thread_name(const char *s, unsigned long len)
{
    unsigned int i;
    for (i = 0; i < sizeof(thread_names) / sizeof(thread_names[0]); i++) {
        if (vf_eq(s, len, thread_names[i]))
            return 1;
    }
    return 0;
}

static void vf_status_rewrite(char *buf, unsigned long start, unsigned long end)
{
    unsigned long pos = start;

    while (pos < end) {
        unsigned long lstart = pos;
        while (pos < end && buf[pos] != '\n')
            pos++;
        if (pos - lstart > 6 &&
            vf_find(buf + lstart, 6, "Name:\t", 6) == buf + lstart) {
            unsigned long vlen = (pos - lstart) - 6;
            if (vf_is_thread_name(buf + lstart + 6, vlen)) {
                vf_blank(buf + lstart + 6, vlen);
                vf_hits++;
            }
        }
        if (pos < end)
            pos++;
    }
}

static void vf_task_name_rewrite(char *buf, unsigned long start,
                                 unsigned long end)
{
    unsigned long pos = start;

    while (pos < end) {
        unsigned long lstart = pos, len;
        while (pos < end && buf[pos] != '\n')
            pos++;
        len = pos - lstart;
        while (len > 0 && (buf[lstart + len - 1] == ' ' ||
                           buf[lstart + len - 1] == '\t'))
            len--;
        if (len > 0 && vf_is_thread_name(buf + lstart, len)) {
            vf_blank(buf + lstart, len);
            vf_hits++;
        }
        if (pos < end)
            pos++;
    }
}

/* ---------- seq_file hooks ---------- */

static void vf_seq_before(hook_fargs2_t *args, void *udata)
{
    vf_seq_head_t *m = (vf_seq_head_t *)args->arg0;
    (void)udata;
    if (m != 0)
        args->local.data0 = m->count;
}

static int vf_range_ok(vf_seq_head_t *m, hook_fargs2_t *args,
                       unsigned long *start, unsigned long *end)
{
    if (m == 0 || m->buf == 0 || !is_target_reader())
        return 0;
    *start = (unsigned long)args->local.data0;
    *end = m->count;
    if (m->size != 0 && *end > m->size)
        *end = m->size;
    if (*end <= *start || *end > 65536)
        return 0;
    return 1;
}

static void vf_maps_after(hook_fargs2_t *args, void *udata)
{
    vf_seq_head_t *m = (vf_seq_head_t *)args->arg0;
    unsigned long start, end, pos;
    (void)udata;

    if (!vf_range_ok(m, args, &start, &end))
        return;
    pos = start;
    while (pos < end) {
        unsigned long lstart = pos;
        while (pos < end && m->buf[pos] != '\n')
            pos++;
        vf_capture_ld_base(m->buf + lstart, pos - lstart);
        vf_maps_line(m->buf + lstart, pos - lstart);
        if (pos < end)
            pos++;
    }
}

static void vf_status_after(hook_fargs2_t *args, void *udata)
{
    vf_seq_head_t *m = (vf_seq_head_t *)args->arg0;
    unsigned long start, end;
    (void)udata;

    if (!vf_range_ok(m, args, &start, &end))
        return;
    vf_status_rewrite(m->buf, start, end);
}

static void vf_task_name_after(hook_fargs2_t *args, void *udata)
{
    vf_seq_head_t *m = (vf_seq_head_t *)args->arg0;
    unsigned long start, end;
    (void)udata;

    if (!vf_range_ok(m, args, &start, &end))
        return;
    vf_task_name_rewrite(m->buf, start, end);
}


/* Optional target-scoped self-signal guard, enabled by "ctl0 comm:<name>".
 * Only suppresses fatal signals a guarded process sends to itself; no effect
 * on other processes or on signals sent to other pids. */
static int vf_comm_guarded(void)
{
    char comm[16] = { 0 };
    if (!vf_guard_on || kf_get_task_comm == 0) return 0;
    kf_get_task_comm(comm, sizeof(comm), (void *)current);
    return strncmp(comm, vf_guard_comm, 15) == 0;
}

static void vf_kill_before(hook_fargs2_t *args, void *udata)
{
    int pid, sig;
    (void)udata;
    if (!vf_comm_guarded()) return;
    pid = (int)args->arg0;
    sig = (int)args->arg1;
    if ((pid == kf_task_pid_nr_ns((void *)current, 1, 0) || pid == -1) && (sig == 9 || sig == 15 || sig == 6 || sig == 19)) {
        args->arg1 = 0;
        vf_guard_hits++;
    }
}

static void vf_tgkill_before(hook_fargs2_t *args, void *udata)
{
    int tgid, sig;
    (void)udata;
    if (!vf_comm_guarded()) return;
    tgid = (int)args->arg0;
    sig = (int)args->arg2;
    if ((tgid == kf_task_pid_nr_ns((void *)current, 1, 0) || tgid == -1) && (sig == 9 || sig == 15 || sig == 6 || sig == 19)) {
        args->arg2 = 0;
        vf_guard_hits++;
    }
}

static void vf_clone_before(hook_fargs2_t *args, void *udata);

/* ---------- kernel-side clone TLS redirect (covers raw svc clone) ---------- */
/* User-memory access and ld_base are obtained without opaque task/mm fields:
 * _copy_from_user/_copy_to_user are resolved via kallsyms, and libDexHelper.so's
 * base is captured when the target reads its own /proc/self/maps. Only the data
 * pointer at tls+96 is rewritten to an existing RET inside the same module. */
static unsigned long (*kf_copy_from_user)(void *, const void __user *, unsigned long);
static unsigned long (*kf_copy_to_user)(void __user *, const void *, unsigned long);
static int (*kf_probe_user_read)(void *, const void __user *, unsigned long);
static int (*kf_probe_user_write)(void __user *, const void *, unsigned long);
static unsigned long vf_ld_base;
static unsigned long vf_ret_off = 0x6a160UL;

static int vf_user_read(void *dst, const void __user *src, unsigned long n)
{
    if (kf_copy_from_user) return kf_copy_from_user(dst, src, n) == 0 ? 0 : -1;
    if (kf_probe_user_read) return kf_probe_user_read(dst, src, n);
    return -1;
}

static int vf_user_write(void __user *dst, const void *src, unsigned long n)
{
    if (kf_copy_to_user) return kf_copy_to_user(dst, src, n) == 0 ? 0 : -1;
    if (kf_probe_user_write) return kf_probe_user_write(dst, src, n);
    return -1;
}

static void vf_capture_ld_base(const char *line, unsigned long len)
{
    unsigned long base = 0;
    int i;
    if (!vf_find(line, len, "libDexHelper.so", 15)) return;
    for (i = 0; i < 16 && i < len; i++) {
        int v = vf_hexv(line[i]);
        if (v < 0) break;
        base = (base << 4) | (unsigned long)v;
    }
    if (base != 0) vf_ld_base = base;
}

static void vf_clone_before(hook_fargs2_t *args, void *udata)
{
    struct pt_regs *regs;
    unsigned long flags, tls, entry, stub;
    (void)udata;

    if (target_tgid < 0 && !vf_guard_on) return;
    if (target_tgid >= 0 && target_tgid != 0 && kf_task_pid_nr_ns((void *)current, 1, 0) != target_tgid) return;
    if (!kf_sys_clone || !args || !args->arg0 || vf_ld_base == 0) return;
    regs = (struct pt_regs *)args->arg0;
    flags = regs->regs[0];
    tls = regs->regs[4];           /* x4 = tls on __arm64_sys_clone(pt_regs *) */
    if (!(flags & 0x80000UL) || tls == 0) return;
    if (vf_user_read(&entry, (void __user *)(tls + 96), sizeof(entry)) != 0) return;
    {
        static const unsigned long detect_offs[] = {
            0x2c91cUL, 0x45020UL, 0x3de0cUL, 0x59620UL,
            0x4624cUL, 0x4b348UL, 0x4c020UL
        };
        unsigned long off = entry - vf_ld_base, k;
        if (entry < vf_ld_base || off >= 0xf2000UL) return;
        for (k = 0; k < sizeof(detect_offs) / sizeof(detect_offs[0]); k++)
            if (off == detect_offs[k]) goto do_redirect;
        return;
    }
do_redirect:
    stub = vf_ld_base + vf_ret_off;
    if (vf_user_write((void __user *)(tls + 96), &stub, sizeof(stub)) == 0)
        vf_clone_redirects++;
}

/* ---------- module entry points ---------- */

static long vf_init(const char *args, const char *event, void *__user reserved)
{
    int ret;
    (void)event;
    (void)reserved;

    target_tgid = vf_parse_pid(args);
    kf_task_pid_nr_ns = (int (*)(void *, int, void *))
        kallsyms_lookup_name("__task_pid_nr_ns");
    if (kf_task_pid_nr_ns == 0) {
        pr_err("[vma_view_filter] __task_pid_nr_ns not found\n");
        return -1;
    }

    kf_show_map_vma = (void *)kallsyms_lookup_name("show_map_vma");
    if (kf_show_map_vma != 0) {
        ret = hook_wrap2(kf_show_map_vma, vf_seq_before, vf_maps_after, 0);
        if (ret != 0) {
            pr_warn("[vma_view_filter] hook show_map_vma failed: %d\n", ret);
            kf_show_map_vma = 0;
        }
    } else {
        pr_warn("[vma_view_filter] show_map_vma not found\n");
    }

    kf_show_smap = (void *)kallsyms_lookup_name("show_smap");
    if (kf_show_smap != 0) {
        ret = hook_wrap2(kf_show_smap, vf_seq_before, vf_maps_after, 0);
        if (ret != 0) {
            pr_warn("[vma_view_filter] hook show_smap failed: %d\n", ret);
            kf_show_smap = 0;
        }
    } else {
        pr_warn("[vma_view_filter] show_smap not found\n");
    }

    kf_proc_pid_status = (void *)kallsyms_lookup_name("proc_pid_status");
    if (kf_proc_pid_status != 0) {
        ret = hook_wrap2(kf_proc_pid_status, vf_seq_before, vf_status_after, 0);
        if (ret != 0) {
            pr_warn("[vma_view_filter] hook proc_pid_status failed: %d\n", ret);
            kf_proc_pid_status = 0;
        }
    } else {
        pr_warn("[vma_view_filter] proc_pid_status not found\n");
    }

    kf_proc_task_name = (void *)kallsyms_lookup_name("proc_task_name");
    if (kf_proc_task_name != 0) {
        ret = hook_wrap2(kf_proc_task_name, vf_seq_before, vf_task_name_after, 0);
        if (ret != 0) {
            pr_warn("[vma_view_filter] hook proc_task_name failed: %d\n", ret);
            kf_proc_task_name = 0;
        }
    } else {
        pr_warn("[vma_view_filter] proc_task_name not found\n");
    }

    kf_get_task_comm = (void *)kallsyms_lookup_name("__get_task_comm");
    if (kf_get_task_comm == 0)
        pr_warn("[vma_view_filter] __get_task_comm not found\n");
    kf_sys_kill = (void *)kallsyms_lookup_name("__arm64_sys_kill");
    if (kf_sys_kill != 0) {
        ret = hook_wrap2(kf_sys_kill, vf_kill_before, 0, 0);
        if (ret != 0) { pr_warn("[vma_view_filter] hook __arm64_sys_kill failed: %d\n", ret); kf_sys_kill = 0; }
    }
    kf_sys_tgkill = (void *)kallsyms_lookup_name("__arm64_sys_tgkill");
    if (kf_sys_tgkill != 0) {
        ret = hook_wrap2(kf_sys_tgkill, vf_tgkill_before, 0, 0);
        if (ret != 0) { pr_warn("[vma_view_filter] hook __arm64_sys_tgkill failed: %d\n", ret); kf_sys_tgkill = 0; }
    }
    kf_copy_from_user = (void *)kallsyms_lookup_name("_copy_from_user");
    kf_copy_to_user = (void *)kallsyms_lookup_name("_copy_to_user");
    kf_probe_user_read = (void *)kallsyms_lookup_name("probe_user_read");
    kf_probe_user_write = (void *)kallsyms_lookup_name("probe_user_write");
    kf_sys_clone = (void *)kallsyms_lookup_name("__arm64_sys_clone");
    if (kf_sys_clone != 0) {
        ret = hook_wrap2(kf_sys_clone, vf_clone_before, 0, 0);
        if (ret != 0) { pr_warn("[vma_view_filter] hook __arm64_sys_clone failed: %d\n", ret); kf_sys_clone = 0; }
    }

    pr_info("[vma_view_filter] init version=1.0.5 target=%d "
            "maps=%d smaps=%d status=%d comm=%d\n",
            target_tgid, kf_show_map_vma != 0, kf_show_smap != 0,
            kf_proc_pid_status != 0, kf_proc_task_name != 0);
    return 0;
}

static long vf_control(const char *ctl_args, char *__user out_msg, int outlen)
{
    (void)out_msg;
    (void)outlen;
    if (ctl_args && strncmp(ctl_args, "comm:", 5) == 0) {
        const char *p = ctl_args + 5;
        unsigned long i = 0;
        while (i < 15 && p[i] != 0 && p[i] != ' ') {
            vf_guard_comm[i] = p[i];
            i++;
        }
        vf_guard_comm[i] = 0;
        vf_guard_on = (i > 0);
    } else if (ctl_args && strncmp(ctl_args, "off", 3) == 0) {
        vf_guard_on = 0;
        target_tgid = -1;
    } else {
        target_tgid = vf_parse_pid(ctl_args);
    }
    pr_info("[vma_view_filter] control target_tgid=%d guard=%d:%s guard_hits=%lu clone_redir=%lu hits=%lu\n",
            target_tgid, vf_guard_on, vf_guard_comm, vf_guard_hits, vf_clone_redirects, vf_hits);
    return 0;
}

static long vf_exit(void *__user reserved)
{
    (void)reserved;
    if (kf_show_map_vma != 0) {
        hook_unwrap(kf_show_map_vma, vf_seq_before, vf_maps_after);
        kf_show_map_vma = 0;
    }
    if (kf_show_smap != 0) {
        hook_unwrap(kf_show_smap, vf_seq_before, vf_maps_after);
        kf_show_smap = 0;
    }
    if (kf_proc_pid_status != 0) {
        hook_unwrap(kf_proc_pid_status, vf_seq_before, vf_status_after);
        kf_proc_pid_status = 0;
    }
    if (kf_proc_task_name != 0) {
        hook_unwrap(kf_proc_task_name, vf_seq_before, vf_task_name_after);
        kf_proc_task_name = 0;
    }
    if (kf_sys_kill != 0) { hook_unwrap(kf_sys_kill, vf_kill_before, 0); kf_sys_kill = 0; }
    if (kf_sys_tgkill != 0) { hook_unwrap(kf_sys_tgkill, vf_tgkill_before, 0); kf_sys_tgkill = 0; }
    if (kf_sys_clone != 0) { hook_unwrap(kf_sys_clone, vf_clone_before, 0); kf_sys_clone = 0; }
    pr_info("[vma_view_filter] exit guard_hits=%lu clone_redir=%lu hits=%lu\n", vf_guard_hits, vf_clone_redirects, vf_hits);
    return 0;
}

KPM_INIT(vf_init);
KPM_CTL0(vf_control);
KPM_EXIT(vf_exit);
