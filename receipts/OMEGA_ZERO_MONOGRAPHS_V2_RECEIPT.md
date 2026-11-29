# OMSC01 Auditable Verification Receipt — Six Full-Length Omega-Zero Monographs (`v2.1.0`, `2026-11-29`)

- **Repository:** `zenodo` (`omega-principia`, pure seeded `OM-2` Stage-9 dual-capsule monograph gatekeeper `src/omsci_oz_monograph_gate.om`, `gate_oz_monographs.sh`, `publish_oz_monographs.sh`)
- **Author & Voice:** M. Drake Stapleton (sole human author, strict first-person singular `I`/`my`/`me`, zero editorial `we`/`our`/`us`, transparent non-author `ai_disclosure`).
- **Purity Compliance:** `100%` pure seeded `OM-2` Stage-9 sealing (`src/omsci_oz_monograph_gate.om`, `50K` Apple Silicon Mach-O & static Linux AArch64 ELF), zero `gcc`, zero `.c`/`.h`, zero `libc`, zero Python on the `OMSC01` verification/emission path.
- **Cross-Platform Bit-Exact Parity (`Darwin/arm64 == DGX Spark Linux/aarch64`):**
  - All `6/6` emitted `.tex` monographs match bit-for-bit across Apple Silicon macOS (`~/.local/bin/omc target a64macos`) and NVIDIA DGX Spark (`~/canon/omega-mv/seed/out/omc`), sealed by `12` adversarial tamper/mismatch negative controls (`rc=61`, `0` stdout bytes) + `LIVE0`/`PUBX0` (`rc=67`).
  - All `6/6` compiled PDFs (`tectonic`, `0` errors, `0` undefined references/citations) total **`137` pages** (`23, 24, 20, 24, 23, 23` pages).
- **Immutable Prior Manifests (`100% OK`, untouched):**
  - `paper/oz_SHA256SUMS.txt` (`OK`), `paper/oz_vault_SHA256SUMS.txt` (`OK`), `paper/oz_gene_SHA256SUMS.txt` (`OK`), `paper/oz_om4_SHA256SUMS.txt` (`OK`), and new `paper/monographs/SHA256SUMS.txt` (`27/27 OK`).

## Live Zenodo `v2.1.0` Monograph Publications (`6/6` Published & HTTP 200 Verified)

| # | Monograph | Pages | Zenodo `v2.1.0` Permanent DOI & Live URL | Concept DOI | Parent `v1` Record | Existing Live alphaXiv URL |
|---|---|---:|---|---|---|---|
| 1 | `01-mdl-crystal` | 23 | `10.5281/zenodo.24663040` — https://zenodo.org/records/24663040 | `10.5281/zenodo.24658915` | https://zenodo.org/records/24658916 | https://www.alphaxiv.org/abs/2611.mdl-crystal-resource-weighted-two-part-mdl |
| 2 | `02-gauge-annihilation` | 24 | `10.5281/zenodo.24663110` — https://zenodo.org/records/24663110 | `10.5281/zenodo.24658919` | https://zenodo.org/records/24658920 | https://www.alphaxiv.org/abs/2611.syntactic-gauge-annihilation-fp8-fingerprint |
| 3 | `03-wormhole-seed` | 20 | `10.5281/zenodo.24663117` — https://zenodo.org/records/24663117 | `10.5281/zenodo.24662150` | https://zenodo.org/records/24662151 | https://www.alphaxiv.org/abs/2611.sub-microsecond-24-byte-executable-gene-teleportation |
| 4 | `04-eigen-swarm` | 24 | `10.5281/zenodo.24663123` — https://zenodo.org/records/24663123 | `10.5281/zenodo.24658929` | https://zenodo.org/records/24658930 | https://www.alphaxiv.org/abs/2611.eigen-swarm-proposed-l2-specialist-swarm |
| 5 | `05-mdl-reactor` | 23 | `10.5281/zenodo.24663203` — https://zenodo.org/records/24663203 | `10.5281/zenodo.24658939` | https://zenodo.org/records/24658940 | https://www.alphaxiv.org/abs/2611.self-collapsing-mdl-reactor |
| 6 | `06-zero-file-ring` | 23 | `10.5281/zenodo.24663208` — https://zenodo.org/records/24663208 | `10.5281/zenodo.24658935` | https://zenodo.org/records/24658936 | https://www.alphaxiv.org/abs/2611.killing-the-file-wx-stencil-ring |

- **alphaXiv `v2` Queue Note:** All 6 `v1` alphaXiv records above are live (HTTP `200`). Pushing the `v2.1.0` full-length PDFs via `publish_paper(new_version_of=...)` returned `"The user has a publication in progress on alphaXiv. Finish or discard it there first."` Once the open web draft on `alphaxiv.org` is finished or discarded, run `sh publish_oz_monographs.sh --paper all --alphaxiv-only --publish` to push all 6 alphaXiv `v2` versions idempotently without altering Zenodo.

## Verified `.tex` & `.pdf` SHA-256 Digests (`paper/monographs/SHA256SUMS.txt`)

- `paper/monographs/01-mdl-crystal.tex`: `1ac31a4f298ae012ef0cd03aefdf278bfc0e90e2173f4b35b2dec2cbc4c2a706` | `.pdf`: `2dc06ca9519144cf183446b0c93521750e9c41e25895c9fed7de8a1acabecccd`
- `paper/monographs/02-gauge-annihilation.tex`: `0539a5da1c29dd46627699c6d3b6d1337c373765974ec6ff141a536604e7e0de` | `.pdf`: `5108268b50b30688a1d332162b822ba87c87096138c0878c9724c62cc0531686`
- `paper/monographs/03-wormhole-seed.tex`: `093a7d07f1fce728bb532cf917418f9d69b113634243072ec6037ae58aad7a52` | `.pdf`: `9d586740fbeb5748c94b129828d86274565889b56b30966b30d132f26a16089b`
- `paper/monographs/04-eigen-swarm.tex`: `efee51f4de31bb1becaa09718bdcbe627e931a17cb01f5845fb86155f3daf24e` | `.pdf`: `98efd0e43e6bec216a375982cec89202ae0504cf2a6fa629bd7d4f6a9b5a4e35`
- `paper/monographs/05-mdl-reactor.tex`: `f4343d3ec01e74c8c10e1256be0c7ed8ea330a179608fd52fe4fc9ca50cb559f` | `.pdf`: `1cb20c99a887cef9d28f18c30f0ccf878ba5695fcf6e1fe0e68f3d690c0f2818`
- `paper/monographs/06-zero-file-ring.tex`: `5bec1f7963c381b55fe3cc971a31516d3761e3b733ed99f54e5b1f4b75cf2e36` | `.pdf`: `12ac43d1dad8a934998e29227ee03a4e24bb5d64797deebebbaacc2040dc1f19`

## Formal Verification & Companion Silicon Scope

- **Lean 4.36.0 Suite (`5/5` files re-verified on DGX Spark `~/.elan/bin/lean`, `46/46` theorems, `0 sorry`, `0 native_decide`, standard core axioms only):** `proofs/OmegaZeroSeriesProofs.lean` (`17`), `proofs/EigenSwarmVaultProofs.lean` (`9`), `proofs/GeneColliderProofs.lean` (`10`), `proofs/Om4LatticeProofs.lean` (`6`), `proofs/Om4PackProofs.lean` (`4`).
- **Companion Empirical DOIs Cited:** https://zenodo.org/records/24660705 (`oz_eigen_swarm_vault`), https://zenodo.org/records/24662151 (`oz_gene_collider`), https://zenodo.org/records/24662414 (`oz_om4_lattice`).
- **Driverless GB10 VFIO Scope:** All live Blackwell GB10 doorbell co-execution figures integrated into Monographs 03–06 carry scope `MICROKERNEL_SASS_PASS` (`payload_bytes=512`, `nvidia_mods=0`, fail-closed `dmesg` `XID_DELTA=0`, `fault_st=0x0`).

```yaml
audit_metadata:
  verdict: PASS
  workload_scope: MICROKERNEL_SASS_PASS
  payload_bytes: 512
  xid_delta: 0
  lean_files_passed: 5
  lean_files_total: 5
  theorems_passed: 46
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (6x 1-bit capsule tamper rc=61 + 6x cross-paper capsule mismatch rc=61 + 6x LIVE0/PUBX0 rc=67 + 17 Lean 4 broken-model controls across the 5 proof files)
  broken_model_controls:
    - { name: "neg_ctrl_broken_greedy_misses_joint_optimum", refuted: true }
    - { name: "neg_ctrl_deg_2_18_violates_strict_bound", refuted: true }
    - { name: "neg_ctrl_fixed_public_probes_spoofable", refuted: true }
    - { name: "neg_ctrl_naive_weight_equality_false", refuted: true }
    - { name: "neg_ctrl_unversioned_decoder_silent_corruption", refuted: true }
    - { name: "neg_ctrl_broken_rwx_allows_simultaneous_wx", refuted: true }
    - { name: "neg_ctrl_untagged_gene16_prefixes_gene24", refuted: true }
    - { name: "neg_ctrl_fp32_overflow_past_2p24", refuted: true }
    - { name: "neg_ctrl_2to4_invalid_selector_rejected", refuted: true }
```
