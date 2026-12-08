# Seeded Omega Compiler (`omc`) Pin & Multi-Target Sync Runbook

**Status:** **LIVE SYNCED & VERIFIED.** Canonical 3-platform compiler fixpoint built, cold-bootstrapped, and landed in `omega-mv` (`dbc6fed8cab1574f59b485df4f5093f24cddff06` on Interplane / `f30c6fd36ad0a374ecd30d9fa728d4e6b21dd9f1` on GitHub via PR #66, identical tree). All 9 synchronized release files (`linux-aarch64`, `macos-arm64`, `linux-x86_64`) are deployed to `interplane.io` (`2521f445b348308bff70bb6086413b2183125747`, Pi 5 `hub` + Spark edge mirror), verified live HTTP 200 with exact archive & extracted binary SHA-256 matches, and pinned in-repo via `TOOLCHAIN_PIN.sha256`, `verify_node.sh`, `run_collider.sh`, `scripts/REPRODUCE_TEMPLATE.md`, and `.github/workflows/omp-witness-x86.yml`.

## 1. What This Unlocks & Root Cause of Audit Defect #2

External audit PR #2 (`drakestapleton/omega-principia#2`) identified two defects in compiler provenance and x86_64 reproducibility:

1. **No in-repo compiler hash pin:** `verify_node.sh` and `run_collider.sh` previously downloaded both the compiler `.tar.gz` and its `.sha256` manifest from the same server (`interplane.io` under `/omega/downloads/`, linked from https://interplane.io/omega/#downloads), verifying transfer integrity rather than authenticity.
2. **Unsynced platform binaries and 59 `error 12` failures on `linux-x86_64`:** Public downloads previously served three different November 2026 commits (`3086ed3ca106` Nov 16 for `linux-aarch64`, `1ad353af8` Nov 18 for `macos-arm64`, and `bb1f6ccb` Nov 24 for `linux-x86_64`). Contrary to the initial assumption that `bb1f6ccb` was older than `3086ed3ca106`, `bb1f6ccb` was 8 days newer; all 59 `error 12` (16-register pool exhaustion) failures on `x86_64` occurred because:
   - On AArch64 (`xtarget == 0`), `binop` uses `fvop`, which loads float literals directly into scratch SIMD registers `v0`/`v1` with **0** pool registers allocated.
   - On x86-64 (`xtarget != 0`), `xfbinop` calls `matreg` on every float operand and literal, allocating **+1 pool register per float constant**. Prior to `omega-mv` commit `2f1ae22f4` (2026-12-05, OM-2 dead-local register recycling and stack-slot spilling), this pushed 59 float-heavy SU(3)/Yang-Mills engines past the 16-register ceiling.
   - Even after `2f1ae22f4` and `eaa0563de` (2026-12-05), two SHA-256-pinned aggregators (`src/su3_gevp24_agg.om:1026` and `src/su3_wave2_gevp_agg.om:972`) still hit `error 12` in their 8-line `curCreutz` function (`np=2`, `ldef=4`, `mop=7`, `tot=13 <= 14`) because `sp_fin` kept Regime 1 (`sp_rec=0, sp_cap=0`) without doubling `sp_mop` for `xtarget != 0`.

### Compiler Fix Landed in `omega-mv` (`dbc6fed8c`)

In `omega-mv` commit `dbc6fed8cab1574f59b485df4f5093f24cddff06` (Interplane `main`, HTTP 200 verified; mirrored to GitHub `main` `f30c6fd36ad0a374ecd30d9fa728d4e6b21dd9f1` via PR #66 with empty tree diff):

- Added 3 lines to `sp_fin` in `seed/omc/omc.om` (`if ne get xtarget 0 0` / `tot = add tot get sp_mop 0` / `end`) and regenerated `d2pin` (`5c73f507126620514b03187df3bad6d621b9738e49d4935a7cb726608287623c`) via canonical `diaggen`.
- Added regression test `f64_cmp_or` to `seed/omc/gate-regalloc.sh` (verified to fail with `error 12` on pre-fix `eaa0563de` and pass natively, on `x86linux` cross-compile, and under `qemu-x86_64` on `dbc6fed8c`).
- Cold-bootstrapped from `seed0.hex` via single-core `nice -n 19 sh seed/omega-from-seed.sh` (and `--verify` PASS) on DGX Spark Linux AArch64 (CPU-only run; GPU workloads `NOT_RUN`, zero device/UEFI/NVRAM/SPI contact).

---

## 2. Live Production Downloads & Host Inventory (Verified 2026-12-08)

All 9 release files on Raspberry Pi 5 `hub` (`/var/www/interplane.io/omega/downloads/`, served by `omega-edge-interplane` on `127.0.0.1:4448` and mirrored to Spark via `edge-mirror.sh`, `interplane.io` `main` `2521f445b348308bff70bb6086413b2183125747`, `check-site.sh` `215/215 PASS`) are now synchronized to `omega-mv` `dbc6fed8cab1574f59b485df4f5093f24cddff06`:

| Platform | Live URL (HTTP 200 Verified) | Archive SHA-256 | Extracted `omc` Binary SHA-256 |
|---|---|---|---|
| `linux-aarch64` | https://interplane.io/omega/downloads/omega-compiler-dbc6fed8c-linux-aarch64.tar.gz | `2bbd8cc9afd74af907960f180706a850fd687e8cb9eca481e4a0a8b34e63e2e4` (228,189 B) | `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` (1,047,704 B) |
| `macos-arm64` | https://interplane.io/omega/downloads/omega-compiler-dbc6fed8c-macos-arm64.tar.gz | `b41f9e415336db6f4bf7fd3cc0ddb1d2e33a33ac86f932730d68c236b6ef70e6` (239,023 B) | `abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c` (1,106,464 B) |
| `linux-x86_64` | https://interplane.io/omega/downloads/omega-compiler-dbc6fed8c-linux-x86_64.tar.gz | `aa65e0121d7698a980716ffd2949b920b9c32b227c93d2ddf15b5318cad87d65` (407,397 B) | `3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc` (7,740,548 B) |

Matching installers and `.sha256` manifests (all HTTP 200 verified, `shasum -a 256 -c` PASS):
- https://interplane.io/omega/downloads/install-omega-dbc6fed8c.sh (`48d4ec1a...`) & https://interplane.io/omega/downloads/omega-dbc6fed8c.sha256 (`ef0863e6...`)
- https://interplane.io/omega/downloads/install-omega-dbc6fed8c-macos-arm64.sh (`2710b805...`) & https://interplane.io/omega/downloads/omega-dbc6fed8c-macos-arm64.sha256 (`85f98e94...`)
- https://interplane.io/omega/downloads/install-omega-dbc6fed8c-x86_64.sh (`8e29f5db...`) & https://interplane.io/omega/downloads/omega-dbc6fed8c-linux-x86_64.sha256 (`822d39eb...`)

Local workstation/Spark checkout notes (intentionally left undisturbed while parallel swarm tracks run):
- MacBook `~/.local/bin/omc` -> `~/workspace/omega-mv-macos/seed/out/omc-macos` (`eaa0563de`, `31e72871...`); `~/workspace/omega-mv` synced to `dbc6fed8c` (`seed/out/omc` = `6ac2b1e7...`).
- Spark `~/git/omega-mv.git` `main` is at `dbc6fed8c` (`6ac2b1e7...`); update Spark `~/canon/omega-mv` (`28fca13d...`) and `~/omega-mv` (`85b84c6d...`) plus MacBook `~/workspace/omega-mv-macos` post-swarm.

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

| Suite / Scope | Prior `bb1f6ccb` (`x86linux`) | Prior `eaa0563de` (`x86linux`) | Live Canonical `dbc6fed8c` (`x86linux`) | Live Canonical `dbc6fed8c` (`a64linux`) |
|---|---:|---:|---:|---:|
| PR #2 59 `error 12` YM engines | 0 / 59 | 57 / 59 (2 `curCreutz` `error 12`) | **59 / 59 (100%)** | **59 / 59 (100%, 59/59 byte-identical to `eaa0563de`)** |
| PR #2 430 audited files | 370 / 430 (59 `e12`, 1 `e3`) | 427 / 430 (2 `e12`, 1 `e3`) | **429 / 430** (`0` `e12`; only `su3_uv_floor_emit_ng_ir.om` fragment) | **429 / 430** |
| Fragment `src/su3_uv_floor_emit_ng_ir.om` + `omega-mv/seed/ng/src/ir.om` | `NOT_RUN` | `rc=0` | **`rc=0` (687,998 B)** | **`rc=0` (95,176 B)** |
| All `src/*su3*.om` (423 files) | `NOT_RUN` | 420 / 423 (2 `e12`, 1 `e3`) | **422 / 423** (`0` `e12`; only fragment) | **422 / 423** |
| All `experiments/ym_overnight_w*/src/*.om` (5 files) | `NOT_RUN` | 5 / 5 | **5 / 5 (100%)** | **5 / 5 (100%)** |
| Full `src/*.om` repo corpus (1,556 files) | `NOT_RUN` | 1,539 / 1,556 (3 `e12`) | **1,541 / 1,556 (`0` CPU `e12`)**\* | — |
| `verify_node.sh` (`105` capsules, `87` live regen, tamper control) | — | PASS | PASS (live HTTPS fetch + pin check: `105/105`, `87/87`, `tamper_rc=61`, `agg_sha256=8ef44b1b...`) | — |

\*The sole `error 12` across all 1,556 files in `src/*.om` is `src/omsci_su2_gb10_sass.om`, which is a device kernel snippet (not a standalone CPU host unit; GPU execution `NOT_RUN`). On `target a64macos`, 19 Linux-only accelerator/20-core engines emit `error 25` (`mapnew`/`mapget`/`pipefds` Linux host syscalls), as expected on Darwin.

### Live `qemu-x86_64` Execution Parity Check (`omc-dbc6fed8c-linux-x86_64`)

Compiled directly by the `3b145ba1...` x86-64 ELF compiler under `nice -n 19 qemu-x86_64` on Spark and compared byte-for-byte against MacBook cross-compilation:

- `src/su3_gevp24_agg.om` -> `0f5368000ee15cfd695ac62d37bbfa89f7d6c46b57c527c2537c4a5f3c952dc2` (bit-exact match)
- `src/su3_wave2_gevp_agg.om` -> `1a518503896721401073e1cac9151ce70436be425e48958a0d28033b8ed6c996` (bit-exact match)
- `src/su3_glueball_corr.om` -> `23038e1c5c3f1fd526021cd48bba86679f3a377414f1be922d85eb27125c863e` (bit-exact match; executed `qemu-x86_64 ./su3_glueball_corr self-test` -> `SELF_TEST PASS`)

---

## 5. CI Hardening (`.github/workflows/omp-witness-x86.yml`)

`.github/workflows/omp-witness-x86.yml` runs on `ubuntu-latest` (`Linux x86_64`) on `push` to `main` and `workflow_dispatch`:
1. Verifies `TOOLCHAIN_PIN.sha256` exists, pins `OMEGA_MV_INTERPLANE_COMMIT=dbc6fed8cab1574f59b485df4f5093f24cddff06`, and carries well-formed 64-hex SHA-256 digests for all 3 `dbc6fed8c` binaries and archives.
2. Downloads live `omega-compiler-dbc6fed8c-linux-x86_64.tar.gz` from `interplane.io`, verifies both the archive (`aa65e012...`) and extracted `omc` binary (`3b145ba1...`) against `TOOLCHAIN_PIN.sha256` (fail-closed `exit 61`), and compiles all 59 previously failing PR #2 YM engines natively on `ubuntu-latest` verifying exact SHA-256 parity against `experiments/audit_compiler_pin_sync/compile_59_x86linux_dbc6fed8c.tsv`.
3. Runs `sh run_collider.sh --submit --attest` (and `verify_node.sh --attest`), which enforce the same in-repo `TOOLCHAIN_PIN.sha256` verification of both archive and binary before executing `omc`.

---

## 6. Reproducing Future Compiler Release Bumps on `interplane.io`

To package and deploy any future synchronized `omega-mv` compiler commit `<COMMIT>` (`<SHORT>`):

1. On Linux AArch64 (GNU `tar` + `gzip -n`), extract `seed/out/omc`, cross-compile `target a64macos` and `target x86linux`, verify 3x3 cross-host fixpoint hashes, and archive `LICENSE`, `NOTICE`, `README.txt` (with exact 40-char `Source commit: <COMMIT>` line), and `omc` using `--format=ustar --owner=0 --group=0 --numeric-owner --mtime="@$TS"` piped to `gzip -n -c`.
2. Generate matching `install-omega-<SHORT>{,-macos-arm64,-x86_64}.sh` installers and `omega-<SHORT>{,-macos-arm64,-linux-x86_64}.sha256` manifests.
3. In a clean worktree of `interplane.io` rebased on `spark/main`, replace the 9 files under `public/omega-downloads/`, update `content/routes.txt:46-54`, `native/site.om:503-511`, `content/omega/index.html:341-347`, `content/index.html:75-77`, `docs/OMEGA-DOWNLOADS.md`, and `scripts/tests/check-site.sh:523-525`, run `build-native.sh`, `./target/site build/verify`, `check-claims.sh`, and `check-site.sh`, commit and push `spark:git/interplane.io.git`, export committed `main`, rebuild, `rsync -rc --delete --chmod=D755,F644 --exclude=.well-known dist/ hub:/var/www/interplane.io/`, and run `~/.local/lib/interplane-forge-ops/edge-mirror.sh`.
4. Verify HTTP 200 and exact archive + extracted `omc` SHA-256 on https://interplane.io/omega/ and all 9 `/omega/downloads/` URLs, then update `TOOLCHAIN_PIN.sha256`, `verify_node.sh`, `run_collider.sh`, `scripts/REPRODUCE_TEMPLATE.md`, and `.github/workflows/omp-witness-x86.yml`.
