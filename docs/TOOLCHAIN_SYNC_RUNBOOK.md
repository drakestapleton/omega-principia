# Seeded Omega Compiler (`omc`) Pin & Multi-Target Sync Runbook

**Status:** Canonical 3-platform compiler fixpoint built, cold-bootstrapped, and landed in `omega-mv` (`dbc6fed8cab1574f59b485df4f5093f24cddff06` on Interplane / `f30c6fd36ad0a374ecd30d9fa728d4e6b21dd9f1` on GitHub via PR #66, identical tree). In-repo cryptographic pinning (`TOOLCHAIN_PIN.sha256`) is live in `verify_node.sh`, `run_collider.sh`, and `.github/workflows/omp-witness-x86.yml`. Live Pi 5 `interplane.io/omega/downloads` files were inspected read-only and remain untouched pending verifier approval and staged `interplane.io` deployment (Section 6).

## 1. What This Unlocks & Root Cause of Audit Defect #2

External audit PR #2 (`drakestapleton/omega-principia#2`) identified two defects in compiler provenance and x86_64 reproducibility:

1. **No in-repo compiler hash pin:** `verify_node.sh` and `run_collider.sh` downloaded both the compiler `.tar.gz` and its `.sha256` manifest from the same server (`interplane.io` under `/omega/downloads/`, linked from https://interplane.io/omega/#downloads), verifying transfer integrity rather than authenticity.
2. **Unsynced platform binaries and 59 `error 12` failures on `linux-x86_64`:** Public downloads served three different November 2026 commits (`3086ed3ca106` Nov 16 for `linux-aarch64`, `1ad353af8` Nov 18 for `macos-arm64`, and `bb1f6ccb` Nov 24 for `linux-x86_64`). Contrary to the initial assumption that `bb1f6ccb` was older than `3086ed3ca106`, `bb1f6ccb` was 8 days newer; all 59 `error 12` (16-register pool exhaustion) failures on `x86_64` occurred because:
   - On AArch64 (`xtarget == 0`), `binop` uses `fvop`, which loads float literals directly into scratch SIMD registers `v0`/`v1` with **0** pool registers allocated.
   - On x86-64 (`xtarget != 0`), `xfbinop` calls `matreg` on every float operand and literal, allocating **+1 pool register per float constant**. Prior to `omega-mv` commit `2f1ae22f4` (2026-12-05, OM-2 dead-local register recycling and stack-slot spilling), this pushed 59 float-heavy SU(3)/Yang-Mills engines past the 16-register ceiling.
   - Even after `2f1ae22f4` and `eaa0563de` (2026-12-05), two SHA-256-pinned aggregators (`src/su3_gevp24_agg.om:1026` and `src/su3_wave2_gevp_agg.om:972`) still hit `error 12` in their 8-line `curCreutz` function (`np=2`, `ldef=4`, `mop=7`, `tot=13 <= 14`) because `sp_fin` kept Regime 1 (`sp_rec=0, sp_cap=0`) without doubling `sp_mop` for `xtarget != 0`.

### Compiler Fix Landed in `omega-mv` (`dbc6fed8c`)

In `omega-mv` commit `dbc6fed8cab1574f59b485df4f5093f24cddff06` (Interplane `main`, HTTP 200 verified; mirrored to GitHub `main` `f30c6fd36ad0a374ecd30d9fa728d4e6b21dd9f1` via PR #66 with empty tree diff):

- Added 3 lines to `sp_fin` in `seed/omc/omc.om` (`if ne get xtarget 0 0` / `tot = add tot get sp_mop 0` / `end`) and regenerated `d2pin` (`5c73f507126620514b03187df3bad6d621b9738e49d4935a7cb726608287623c`) via canonical `diaggen`.
- Added regression test `f64_cmp_or` to `seed/omc/gate-regalloc.sh` (verified to fail with `error 12` on pre-fix `eaa0563de` and pass natively, on `x86linux` cross-compile, and under `qemu-x86_64` on `dbc6fed8c`).
- Cold-bootstrapped from `seed0.hex` via single-core `nice -n 19 sh seed/omega-from-seed.sh` (and `--verify` PASS) on DGX Spark Linux AArch64 (CPU-only run; GPU workloads `NOT_RUN`, zero device/UEFI/NVRAM/SPI contact).

---

## 2. Host & Publication Binary Inventory (Observed 2026-12-08)

| Host / Endpoint | Path | Revision / Role | Binary SHA-256 | Size (B) |
|---|---|---|---|---:|
| **Canonical `omega-mv` `main`** | `seed/out/omc` (`linux-aarch64`) | `dbc6fed8c` (Interplane) / `f30c6fd36` (GitHub) | `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` | 1,047,704 |
| **Canonical `omega-mv` `main`** | `target a64macos` (`macos-arm64`, embedded ad-hoc Mach-O) | `dbc6fed8c` | `abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c` | 1,106,464 |
| **Canonical `omega-mv` `main`** | `target x86linux` (`linux-x86_64`, static ELF) | `dbc6fed8c` | `3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc` | 7,740,548 |
| MacBook (active symlink, untouched during swarm) | `~/.local/bin/omc` -> `~/workspace/omega-mv-macos/seed/out/omc-macos` | `eaa0563de` (`codesign -s - -f` signed) | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` | 1,118,192 |
| MacBook (`omega-mv` checkout) | `~/workspace/omega-mv/seed/out/omc` | `dbc6fed8c` (`linux-aarch64`, synced) | `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` | 1,047,704 |
| Spark (`~/canon/omega-mv`) | `~/canon/omega-mv/seed/out/omc` | Nov 24 pin (stale; update post-swarm) | `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072` | 962,240 |
| Spark (`~/omega-mv`) | `~/omega-mv/seed/out/omc` | `9604db523` (Nov 27; update post-swarm) | `85b84c6de85083e4d9d2368015c1ddcab3d863aada922be0e63d774dddf23134` | 1,012,856 |
| Spark (`~/git/omega-mv.git`) | Bare repo `refs/heads/main` | `dbc6fed8c` (`seed/out/omc` = `6ac2b1e7...`) | `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` | 1,047,704 |
| Pi 5 `hub` (read-only inspected, **untouched**) | `/var/www/interplane.io/omega/downloads/omega-compiler-3086ed3ca106-linux-aarch64.tar.gz` | `3086ed3ca106` (Nov 16) | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` (`omc`) | 912,084 (`omc`) |
| Pi 5 `hub` (read-only inspected, **untouched**) | `/var/www/interplane.io/omega/downloads/omega-compiler-1ad353af8-macos-arm64.tar.gz` | `1ad353af8` (Nov 18 `feat/a64macos-omc`) | `588d55677bfd8973431ed347c8104b6c441671c2ba514e5c6a4e48d91f74f1a7` (`omc`) | 1,003,264 (`omc`) |
| Pi 5 `hub` (read-only inspected, **untouched**) | `/var/www/interplane.io/omega/downloads/omega-compiler-bb1f6ccb-linux-x86_64.tar.gz` | `bb1f6ccb` (Nov 24) | `3a37688c7bdf1b0a06d5f60a0f162fbec7df21e7910067a5407786e84a3005d9` (`omc`) | 7,104,845 (`omc`) |

The `/omega/downloads/` path on `interplane.io` (linked from https://interplane.io/omega/#downloads) is served directly by Raspberry Pi 5 `hub` (`omega-edge-interplane` on `127.0.0.1:4448`, static docroot `/var/www/interplane.io/omega/downloads/`), built and verified by the `interplane.io` repository (`public/omega-downloads/`, `content/routes.txt:46-54`, `native/site.om:501-511`, `content/omega/index.html:337-351`).

---

## 3. Reproducible Cross-Compilation & 3x3 Bit-Exact Fixpoint

From a clean clone of `omega-mv` at commit `dbc6fed8cab1574f59b485df4f5093f24cddff06` (or GitHub `f30c6fd36ad0a374ecd30d9fa728d4e6b21dd9f1`), any of the three host binaries (`linux-aarch64`, `macos-arm64`, `linux-x86_64`) cross-compiles all three targets bit-for-bit:

```sh
# 1. Cold-bootstrap Linux AArch64 omc from seed0.hex (on Linux AArch64):
sh seed/omega-from-seed.sh --verify
# Produces seed/out/omc -> 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173

# 2. Cross-compile native Apple Silicon Mach-O (embedded linker-signed ad-hoc LC_CODE_SIGNATURE):
{ printf 'target a64macos\n'; cat seed/omc/omc.om; } | "$OMC" > omc-dbc6fed8c-macos-arm64
# SHA-256 -> abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c

# 3. Cross-compile static Linux x86_64 ELF:
{ printf 'target x86linux\n'; cat seed/omc/omc.om; } | "$OMC" > omc-dbc6fed8c-linux-x86_64
# SHA-256 -> 3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc

# 4. Cross-compile Linux AArch64 ELF (default target):
"$OMC" < seed/omc/omc.om > omc-dbc6fed8c-linux-aarch64
# SHA-256 -> 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173
```

**Verified 3x3 cross-host fixpoint matrix (all 9 cells bit-exact):**
- Spark `linux-aarch64` (`seed/out/omc`) emits `6ac2b1e7...` (`a64linux`), `abff5060...` (`a64macos`), `3b145ba1...` (`x86linux`).
- MacBook `macos-arm64` (`omc-dbc6fed8c-macos-arm64`) passes `seed/macos/gate-macos.sh` (`gen1 == gen2 == abff5060...`) and emits `6ac2b1e7...`, `abff5060...`, `3b145ba1...`.
- Live `linux-x86_64` (`omc-dbc6fed8c-linux-x86_64` under `qemu-x86_64`) emits `6ac2b1e7...`, `abff5060...`, `3b145ba1...`.
- `seed/omc/gate-regalloc.sh`, `seed/omc/gate-params8.sh`, and `seed/omc/gate-global-view.sh` all PASS natively on MacBook, natively on Spark, and under `qemu-x86_64`.

---

## 4. Empirical Yang-Mills / SU(3) Verification Matrix (`dbc6fed8c`)

Full per-file output hashes for all 59 previously failing engines are recorded in `experiments/audit_compiler_pin_sync/compile_59_x86linux_dbc6fed8c.tsv`.

| Suite / Scope | Published `bb1f6ccb` (`x86linux`) | Stock `eaa0563de` (`x86linux`) | Canonical `dbc6fed8c` (`x86linux`) | Canonical `dbc6fed8c` (`a64linux`) |
|---|---:|---:|---:|---:|
| PR #2 59 `error 12` YM engines | 0 / 59 | 57 / 59 (2 `curCreutz` `error 12`) | **59 / 59 (100%)** | **59 / 59 (100%, 59/59 byte-identical to `eaa0563de`)** |
| PR #2 430 audited files | 370 / 430 (59 `e12`, 1 `e3`) | 427 / 430 (2 `e12`, 1 `e3`) | **429 / 430** (`0` `e12`; only `su3_uv_floor_emit_ng_ir.om` fragment) | **429 / 430** |
| Fragment `src/su3_uv_floor_emit_ng_ir.om` + `omega-mv/seed/ng/src/ir.om` | `NOT_RUN` | `rc=0` | **`rc=0` (687,998 B)** | **`rc=0` (95,176 B)** |
| All `src/*su3*.om` (423 files) | `NOT_RUN` | 420 / 423 (2 `e12`, 1 `e3`) | **422 / 423** (`0` `e12`; only fragment) | **422 / 423** |
| All `experiments/ym_overnight_w*/src/*.om` (5 files) | `NOT_RUN` | 5 / 5 | **5 / 5 (100%)** | **5 / 5 (100%)** |
| Full `src/*.om` repo corpus (1,556 files) | `NOT_RUN` | 1,539 / 1,556 (3 `e12`) | **1,541 / 1,556 (`0` CPU `e12`)**\* | — |
| `verify_node.sh` (`105` capsules, `87` live regen, tamper control) | — | PASS | PASS (`macos-arm64` verified: `105/105`, `87/87`, `tamper_rc=61`, `agg_sha256=8ef44b1b...`) | — |

\*The sole `error 12` across all 1,556 files in `src/*.om` is `src/omsci_su2_gb10_sass.om`, which is a device kernel snippet (not a standalone CPU host unit; GPU execution `NOT_RUN`). On `target a64macos`, 19 Linux-only accelerator/20-core engines emit `error 25` (`mapnew`/`mapget`/`pipefds` Linux host syscalls), as expected on Darwin.

### Live `qemu-x86_64` Execution Parity Check (`omc-dbc6fed8c-linux-x86_64`)

Compiled directly by the `3b145ba1...` x86-64 ELF compiler under `nice -n 19 qemu-x86_64` on Spark and compared byte-for-byte against MacBook cross-compilation:

- `src/su3_gevp24_agg.om` -> `0f5368000ee15cfd695ac62d37bbfa89f7d6c46b57c527c2537c4a5f3c952dc2` (bit-exact match)
- `src/su3_wave2_gevp_agg.om` -> `1a518503896721401073e1cac9151ce70436be425e48958a0d28033b8ed6c996` (bit-exact match)
- `src/su3_glueball_corr.om` -> `23038e1c5c3f1fd526021cd48bba86679f3a377414f1be922d85eb27125c863e` (bit-exact match; executed `qemu-x86_64 ./su3_glueball_corr self-test` -> `SELF_TEST PASS`)

---

## 5. CI Inspection (`.github/workflows/omp-witness-x86.yml`)

`.github/workflows/omp-witness-x86.yml` runs on `ubuntu-latest` (`Linux x86_64`) on `push` to `main` and `workflow_dispatch`:
- Invokes `sh run_collider.sh --submit --attest`, which calls `verify_node.sh --attest`.
- **Previously:** Both scripts downloaded `omega-compiler-bb1f6ccb-linux-x86_64.tar.gz` and `omega-bb1f6ccb-linux-x86_64.sha256` from `interplane.io` `/omega/downloads/` and compared the tarball only against the `.sha256` from the same server.
- **Now:** Both `verify_node.sh` and `run_collider.sh` read `$ROOT/TOOLCHAIN_PIN.sha256` and fail closed (`exit 61`) unless BOTH the downloaded archive SHA-256 AND the extracted `omc` binary SHA-256 match the in-repo pin. Download URLs intentionally remain on the live `interplane.io/omega/downloads` filenames until Section 6 deploys the `dbc6fed8c` tarballs, avoiding any CI HTTP 404 window.

---

## 6. Runbook: Syncing `interplane.io/omega/downloads` & Switching CI to `dbc6fed8c`

> Execute this runbook only **after** `@verifier` approves Defect #2. Do not overwrite live `/var/www/interplane.io/omega/downloads/` directly without running the `interplane.io` static verifier.

### Step A: Build Deterministic Reproducible Tarballs & Installers (on Linux with GNU `tar` + `gzip`)

```sh
set -eu
COMMIT=dbc6fed8cab1574f59b485df4f5093f24cddff06
SHORT=dbc6fed8c
TS=$(git -C ~/omega-mv show -s --format=%ct "$COMMIT")
OMC_A64="$HOME/omega-mv/seed/out/omc"
OUT=/tmp/omega-downloads-$SHORT
mkdir -p "$OUT"

# Cross-compile and verify all 3 canonical binaries against TOOLCHAIN_PIN.sha256
cp "$OMC_A64" "$OUT/omc-linux-aarch64"
{ printf 'target a64macos\n'; cat ~/omega-mv/seed/omc/omc.om; } | "$OMC_A64" > "$OUT/omc-macos-arm64"
{ printf 'target x86linux\n'; cat ~/omega-mv/seed/omc/omc.om; } | "$OMC_A64" > "$OUT/omc-linux-x86_64"

sha256sum -c <<'EOF'
6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173  /tmp/omega-downloads-dbc6fed8c/omc-linux-aarch64
abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c  /tmp/omega-downloads-dbc6fed8c/omc-macos-arm64
3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc  /tmp/omega-downloads-dbc6fed8c/omc-linux-x86_64
EOF

# Package each target deterministically (ustar, uid/gid 0, commit mtime, gzip -n)
pack_one() {
  plat="$1" bin="$2" desc="$3" note_line="$4"
  st=$(mktemp -d)
  trap 'rm -rf "$st"' RETURN
  umask 022
  git -C ~/omega-mv show "$COMMIT:LICENSE" > "$st/LICENSE"
  git -C ~/omega-mv show "$COMMIT:NOTICE" > "$st/NOTICE"
  cp "$bin" "$st/omc"
  REPO_URL="https://interplane.io/drakestapleton/omega-mv"
  printf 'Omega compiler for %s\nSource: %s\nSource commit: %s (main)\n%s\n' \
    "$desc" "$REPO_URL" "$COMMIT" "$note_line" > "$st/README.txt"
  chmod 644 "$st/LICENSE" "$st/NOTICE" "$st/README.txt"
  chmod 755 "$st/omc"
  tar --format=ustar --owner=0 --group=0 --numeric-owner --mtime="@$TS" \
    -C "$st" -cf "$st/pkg.tar" LICENSE NOTICE README.txt omc
  gzip -n -c "$st/pkg.tar" > "$OUT/omega-compiler-${SHORT}-${plat}.tar.gz"
}

pack_one linux-aarch64 "$OUT/omc-linux-aarch64" "AArch64 Linux" "Binary in source: seed/out/omc"
pack_one macos-arm64 "$OUT/omc-macos-arm64" "macOS (Apple Silicon, arm64)" "Use 'target a64macos' on line 1 to emit native macOS arm64 Mach-O binaries."
pack_one linux-x86_64 "$OUT/omc-linux-x86_64" "x86-64 Linux and Windows (WSL 2)" "Use 'target x86linux' on line 1 to emit native x86-64 Linux / WSL 2 executables."
```

Generate the 3 matching installer scripts (`install-omega-dbc6fed8c.sh`, `install-omega-dbc6fed8c-macos-arm64.sh`, `install-omega-dbc6fed8c-x86_64.sh` pinning both archive and binary SHA-256s) and the 3 `.sha256` manifests (`omega-dbc6fed8c.sha256`, `omega-dbc6fed8c-macos-arm64.sha256`, `omega-dbc6fed8c-linux-x86_64.sha256`).

### Step B: Update, Verify & Deploy `interplane.io` (Static Site -> Pi 5 `hub`)

1. In a clean worktree of `interplane.io` rebased on `spark/main`:
   - Replace the 9 files under `public/omega-downloads/` with the 9 `dbc6fed8c` files (3 tarballs, 3 installers, 3 `.sha256` manifests).
   - Update `content/routes.txt` lines 46-54 (exact 9 routes under `/omega/downloads/`).
   - Update `native/site.om` lines 503-511 (`odloadsums`, `odloadpin`, `odmloadsums`, `odmloadpin`, `odxloadsums`, `odxloadpin`, `odcommit` = `dbc6fed8cab1574f59b485df4f5093f24cddff06`).
   - Update `content/omega/index.html` lines 335-351 (all 3 platforms now share canonical commit `dbc6fed8cab1574f59b485df4f5093f24cddff06`) and `docs/OMEGA-DOWNLOADS.md`.
2. Build and run all static site gates on Spark using the pinned `omc` from `interplane.io/native/omc.sha256`:
   ```sh
   OMC="$PINNED_OMC" sh scripts/build-native.sh target/site
   ./target/site build dist dist-hop
   ./target/site verify dist dist-hop
   sh scripts/tests/check-claims.sh --hop content/hop.release.txt dist dist-hop
   OMC="$PINNED_OMC" OMEGA_GIT=/nonexistent sh scripts/tests/check-site.sh
   ```
3. Commit and push `main` to `spark:git/interplane.io.git`, export via `git archive`, build, and sync to Pi 5 `hub`:
   ```sh
   rsync -rc --delete --chmod=D755,F644 --exclude=.well-known dist/ hub:/var/www/interplane.io/
   ~/.local/lib/interplane-forge-ops/edge-mirror.sh
   ```
4. Verify HTTP 200 and exact SHA-256 on all 9 live files under `interplane.io` `/omega/downloads/` and verify https://interplane.io/omega/ renders cleanly.

### Step C: Switch `omega-principia` CI & Local Dev Nodes to `dbc6fed8c`

1. Once all 9 `dbc6fed8c` files return HTTP 200 under `interplane.io` `/omega/downloads/`:
   - Add the 3 `omega-compiler-dbc6fed8c-*.tar.gz` SHA-256 lines to `TOOLCHAIN_PIN.sha256`.
   - Switch `TAR`/`SUM`/`PIN_BIN` in `verify_node.sh` and `run_collider.sh` (and `scripts/REPRODUCE_TEMPLATE.md`) from the November fallbacks to `dbc6fed8c`.
   - Add a CI step in `.github/workflows/omp-witness-x86.yml` compiling the 59 SU(3)/YM engines with `target x86linux` on `ubuntu-latest` to enforce zero future regressions.
2. Post-swarm local workstation/Spark hygiene:
   - Update MacBook `~/workspace/omega-mv-macos` to `dbc6fed8c`, rebuild `seed/out/omc-macos` (`abff5060...`), ad-hoc sign, and confirm `~/.local/bin/omc` resolves cleanly.
   - Update Spark `~/omega-mv` and `~/canon/omega-mv` to `dbc6fed8c` (`seed/out/omc` = `6ac2b1e7...`) after active Spark compute jobs finish.
