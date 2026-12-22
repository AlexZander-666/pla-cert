# Clean build record — 2026-12-22 UTC

Purpose: check that the `lean/` tree builds from the pinned toolchain and
dependency revisions in a fresh project directory (no project-local `.lake`).

## Environment and preconditions

- Host: aarch64, 20 logical CPUs (shared), 121 GB RAM.
- Lean: `leanprover/lean4:v4.33.1` (from `lean/lean-toolchain`).
- mathlib and the eight inherited dependencies: revisions pinned in
  `lean/lake-manifest.json` (mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`).
- The project work directory `/tmp/pla_clean_build_r2` was removed and
  re-created (`rm -rf` then `mkdir -p`) immediately before copying
  `PLA-CERT-RELEASE-20261222/lean` into it; there was no project-local `.lake`.
- The host already had the global Mathlib file cache populated. Network was
  used to clone the pinned dependency repositories.

## Steps and observed results

```bash
rm -rf /tmp/pla_clean_build_r2 && mkdir -p /tmp/pla_clean_build_r2
cp -r PLA-CERT-RELEASE-20261222/lean /tmp/pla_clean_build_r2/lean
cd /tmp/pla_clean_build_r2/lean

lake exe cache get
# clones the nine pinned dependencies, then reports:
#   Decompressing 8689 already-cached file(s) (1 already decompressed)
#   No files to download
#   Decompressed 8689 already-cached file(s)
#   Completed successfully in 34700 ms!   CACHE_EXIT=0 (27/27 cache-tool jobs)

lake build
# -> Build completed successfully (8713 jobs).   BUILD_EXIT=0
```

## Scope of this evidence

- This verifies a fresh project working tree with an empty project-local
  `.lake` and a pre-existing host global Mathlib cache.
- It does **not** test downloading the Mathlib cache into an empty global cache
  (`No files to download` in the log); that path remains unverified.
- Full logs: `runs/clean_build/cache_get.log`, `runs/clean_build/build.log`.

After dependency preparation, `bash tests/run_all.sh` (from the project root)
runs offline and regenerates the `runs/` records; verify the frozen MANIFEST
first if those records must be preserved.
