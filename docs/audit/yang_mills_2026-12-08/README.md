# SU(3) Yang–Mills programme audit — 2026-12-08

Status: **IN PROGRESS**. The Lean-proof review and the capsule-provenance review
have not finished yet. This folder holds the evidence gathered so far. The full
report (`AUDIT.md`) will be added when the remaining reviews finish.

Audited source: `drakestapleton/omega-principia` at `491df164ab4a2274e609d1b75028549e35b43b48`.
Scope: the 430 files in `src/` whose names match
`su3|yang|mass_gap|balaban|clay|osterwalder|glueball|polyakov`, plus the related Lean files in `proofs/`.

## Environment (verified, not assumed)

- Linux x86_64, 4 cores, 15 GiB RAM, cloud container. No GPU, so GB10/`sm_121` programs are NOT_RUN.
- Compilers, downloaded from `https://interplane.io/omega/downloads/` (the archive URL that `verify_node.sh` uses):
  - x86_64: omega-mv `bb1f6ccb669716f0171518dcd31f13bfa5d3866d`, `omc` sha256 `3a37688c…3005d9`.
  - aarch64: omega-mv `3086ed3ca1061b2625a48d175cd5ac990e783655`, `omc` sha256 `34d611ca…c6d3`. Run here under `qemu-aarch64-static`.
  - Each archive matched its published `.sha256`. Those manifests come from the same server as the archives, and the repo does not pin the hashes, so the match shows the download arrived intact, not that it is authentic.
- Full hashes: `data/hashes_of_tools_and_binaries.txt`.

## Findings so far

| # | Finding | Status | Evidence |
|---|---|---|---|
| 1 | 36 of the 83 staged capsule programs have at least one `run_stage*` whose every predicate compares only numeric literals, so it cannot fail on any input. | EXERCISED (static) | `data/stage_literal_analysis.json`, `tools/stages.py` |
| 2 | Glueball capsule negative control: `src/omsci_su3_glueball_mass_canyon.om` still prints `PASS` after its internal β=5.70 scalar value is changed 2.221→1.500 (M1) or its continuum value 2.949→9.000 (M2). In M1 the printout still reads `dip=2.221`, because the printed line is fixed text and does not depend on the checked value. It fails only when a value breaks its own hardcoded bound (M3, rc=26). | EXERCISED | `negative_controls/` |
| 3 | The real heatbath engine `src/su3_glueball_corr.om` builds, passes its self-test, and reproduces literature Wilson-action plaquettes at L=8: β=5.7 → 0.54812, β=6.0 → 0.59435, β=6.2 → 0.61395. The literature values (≈0.5492 / 0.5937 / 0.6136) are quoted from memory and were not re-fetched. | EXERCISED | `runs/L8_b*.txt` |
| 4 | That engine prints `status=PASS` even when every 0++ channel is `NOISE`, so its PASS means "the run finished", not "a mass was measured". | EXERCISED | `runs/tiny.txt` |
| 5 | The pinned x86_64 `omc` (`bb1f6ccb`) rejects 60 of the 430 programs: 59 with `error 12` (register-pool overflow, already recorded in `RECEIPT.md:82`), including most `su3_balaban_*_rg16` engines, and 1 with `error 3`. The pinned aarch64 `omc` (`3086ed3`) builds 59 of those 60; the remaining one (`su3_uv_floor_emit_ng_ir.om`) is a fragment that must be concatenated with omega-mv `ir.om`. Engine results therefore cannot be reproduced on x86_64 with the published compiler. | EXERCISED | `data/compile_*.tsv` |
| 6 | Of the 83 capsules, 78 exit 0 on x86_64. 5 need `/tmp/omega_vfio_kern.shm` (GB10 VFIO) and are NOT_RUN. | EXERCISED | `data/capsule_run_x86_64.tsv` |
| 7 | The repo's papers carry explicit scope notices saying the continuum Clay mass gap is not proved. | EXERCISED (text search) | `paper/*.tex` |

## Reproduce

```bash
python3 -I docs/audit/yang_mills_2026-12-08/tools/om_classify.py . /tmp/inv.json
python3 -I docs/audit/yang_mills_2026-12-08/tools/stages.py . /tmp/inv.json /tmp/stages.json
{ printf 'target x86linux\n'; cat src/su3_glueball_corr.om; } | omc > g && chmod +x g && ./g 8 6000 100 100 1 1 0 20266000
```

`tools/*.py` are transitional audit scripts in Python. They are not part of the Omega implementation.
