# vma-view-filter

A small KernelPatch (KPM) module that normalizes one process's view of its own
virtual memory layout while leaving every other reader untouched.

## What it does

For the process selected through `ctl0`, the module rewrites selected fields of
the text produced by the kernel's seq_file output paths:

- `/proc/<pid>/maps` and `/proc/<pid>/smaps` (`show_map_vma`, `show_smap`)
- `/proc/<pid>/status` and `/proc/<pid>/task/<tid>/status` (`proc_pid_status`)
- thread name output (`proc_task_name`)

All rewrites are in-place and equal length: line layout, line count and
`m->count` never change, and no line is removed or added.

## Build

Push to `main` triggers the GitHub Actions workflow, which compiles the module
with the cross toolchain and uploads `vma_view_filter.kpm` as an artifact.

## Usage

```sh
# load (module starts disabled: target_tgid = -1)
kpatch kpm load vma_view_filter.kpm

# scope to one process id
kpatch kpm ctl0 vma_view_filter <pid>

# 0 = all readers (debug), -1 = disabled
kpatch kpm ctl0 vma_view_filter -1

kpatch kpm unload vma_view_filter
```

## Notes

- Only the reader task's tgid is checked (`__task_pid_nr_ns(current, PIDTYPE_TGID)`),
  so `cat /proc/<pid>/maps` from a root shell still shows the original view.
- Requires `show_map_vma`, `show_smap`, `proc_pid_status`, `proc_task_name`
  symbols in `kallsyms` (tested on Linux 4.19 arm64).

## License

GPL-2.0-or-later
