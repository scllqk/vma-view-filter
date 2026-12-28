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
#include <linux/printk.h>
#include <linux/kernel.h>
#include <linux/string.h>
#include <linux/sched.h>
#include <linux/kallsyms.h>

KPM_NAME("vma_view_filter");
KPM_VERSION("1.0.1");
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
static int vf_fmt_hex(char *dst, unsigned long v, int width);

static int target_tgid = -1;
static unsigned long vf_hits;

static void *kf_show_map_vma;
static void *kf_show_smap;
static void *kf_proc_pid_status;
static void *kf_proc_task_name;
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

static int vf_all_zero(const char *p, unsigned long n)
{
    unsigned long i;
    for (i = 0; i < n; i++) {
        if (p[i] != '0')
            return 0;
    }
    return 1;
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

/*
 * Turn a matched line into a plausible file-backed mapping of a real system
 * library so that path-based lookups, file-open probes and ELF symbol scans
 * all resolve to that library instead of the original mapping.
 */
static int vf_disguise_line(char *line, unsigned long len)
{
    static const char fake_path[] = "/system/lib64/libc++.so";
    static const char fake_path_short[] = "/system/lib64/libc.so";
    struct vf_fields f;

    if (!vf_parse_fields(line, len, &f) || f.path_len == 0)
        return 0;

    if (f.path_len >= sizeof(fake_path_short) - 1) {
        vf_blank(line + f.path, f.path_len);
        if (f.path_len >= sizeof(fake_path) - 1)
            vf_copy(line + f.path, fake_path, sizeof(fake_path) - 1);
        else
            vf_copy(line + f.path, fake_path_short,
                    sizeof(fake_path_short) - 1);

        /* a zero offset makes some scanners inspect the mapping's own ELF */
        if (f.off_len >= 8 && vf_all_zero(line + f.off, f.off_len))
            vf_copy(line + f.off, "00001000", 8);

        if (f.dev_len >= 5)
            vf_copy(line + f.dev, "fc:10", 5);

        /* use the alignment gap between inode and path to fit 8 digits */
        if (f.path >= f.ino + 9) {
            vf_blank(line + f.ino, f.path - f.ino);
            vf_copy(line + f.ino, "22306369", 8);
        } else if (f.ino_len >= 8) {
            vf_blank(line + f.ino, f.ino_len);
            vf_copy(line + f.ino, "22306369", 8);
        }

        /* keep offset + mapping size inside the impersonated file size */
        {
            unsigned long i, dash = 0, hs = 0, he = 0;
            int ws = 0, we = 0, h;

            for (i = f.addr; i < f.addr + f.addr_len; i++) {
                if (line[i] == '-') {
                    dash = i;
                    break;
                }
            }
            if (dash != 0) {
                for (i = f.addr; i < dash; i++) {
                    h = vf_hexv(line[i]);
                    if (h < 0)
                        break;
                    hs = (hs << 4) | (unsigned long)h;
                    ws++;
                }
                for (i = dash + 1; i < f.addr + f.addr_len; i++) {
                    h = vf_hexv(line[i]);
                    if (h < 0)
                        break;
                    he = (he << 4) | (unsigned long)h;
                    we++;
                }
                if (ws != 0 && we != 0 && he > hs &&
                    he - hs > 0x200000UL) {
                    if (vf_fmt_hex(line + dash + 1, hs + 0x6a000UL, we))
                        vf_hits++;
                }
            }
        }
    } else {
        /* not enough room for a library path: normalize to plain anonymous */
        vf_blank(line + f.path, f.path_len);
        if (f.off_len >= 8)
            vf_copy(line + f.off, "00000000", 8);
        if (f.dev_len >= 5)
            vf_copy(line + f.dev, "00:00", 5);
        if (f.ino_len > 0) {
            vf_blank(line + f.ino, f.ino_len);
            line[f.ino] = '0';
        }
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

/* write v as lowercase hex, exactly width chars; returns 0 if it does not fit */
static int vf_fmt_hex(char *dst, unsigned long v, int width)
{
    int i;
    for (i = width - 1; i >= 0; i--) {
        int d = (int)(v & 0xF);
        dst[i] = (char)(d < 10 ? ('0' + d) : ('a' + d - 10));
        v >>= 4;
    }
    return v == 0;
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

/*
 * Large read-only libart.so mapping: change the last letter of the path
 * (libart.so -> libarX.so) so that path matching against libart.so misses.
 */
static int vf_hide_ro_art(char *line, unsigned long len)
{
    static const char ro_art[] = "/apex/com.android.art/lib64/libart.so";
    static const char cloaked[] = "/apex/com.android.art/lib64/libarX.so";
    static const char ro[] = " r--";
    unsigned long i = 0, start = 0, end = 0, k, off;
    const char *hit;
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
    if (w == 0 || end <= start || end - start < 0xc00000UL)
        return 0;
    hit = vf_find(line, len, ro_art, sizeof(ro_art) - 1);
    if (hit == 0)
        return 0;
    if (vf_find(line, (unsigned long)(hit - line), ro, sizeof(ro) - 1) == 0)
        return 0;
    off = (unsigned long)(hit - line);
    for (k = 0; k < sizeof(ro_art) - 1; k++) {
        if (ro_art[k] != cloaked[k])
            line[off + k] = cloaked[k];
    }
    vf_hits++;
    return 1;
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
    if (hit)
        vf_disguise_line(line, len);
    vf_fix_big_anon_rx(line, len);
    vf_hide_ro_art(line, len);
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

    pr_info("[vma_view_filter] init version=1.0.1 target=%d "
            "maps=%d smaps=%d status=%d comm=%d\n",
            target_tgid, kf_show_map_vma != 0, kf_show_smap != 0,
            kf_proc_pid_status != 0, kf_proc_task_name != 0);
    return 0;
}

static long vf_control(const char *ctl_args, char *__user out_msg, int outlen)
{
    (void)out_msg;
    (void)outlen;
    target_tgid = vf_parse_pid(ctl_args);
    pr_info("[vma_view_filter] control target_tgid=%d hits=%lu\n",
            target_tgid, vf_hits);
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
    pr_info("[vma_view_filter] exit hits=%lu\n", vf_hits);
    return 0;
}

KPM_INIT(vf_init);
KPM_CTL0(vf_control);
KPM_EXIT(vf_exit);
