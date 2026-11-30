# OMSC01 Auditable Verification Receipt — 5-Paper Omega-Zero Series (`2026-11-29`)

- **Repository:** `zenodo` (`omsci` / `OMSC01` companion Omega-Zero 5-paper series)
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_oz_witness.om`, `src/omsci_oz_p1.om` .. `src/omsci_oz_p5.om`), zero `gcc`, zero `.c`/`.h`, zero `libc`, zero Python on the runtime path.
- **Cross-Platform Bit-Exact Parity (`Darwin/arm64 == Linux/aarch64`):**
  - **Apple Silicon MacBook (`Darwin/arm64`)**: compiled via `~/.local/bin/omc` (`target a64macos`) + ad-hoc `codesign`.
  - **DGX Spark (`Linux/aarch64`)**: compiled via pinned `~/canon/omega-mv/seed/out/omc`, static ELFs (`20K` witness + `27K/24K/23K/22K/24K` translators, `0` libc).
  - All 5 emitted 672-byte `.omp` capsules match bit-for-bit across macOS and Spark:
    1. `paper/oz_mdl_crystal.omp` (`x0=0x20b2afb999a8f1b6`, `root=0x276e43d4fb2f69d9`, `SHA-256: 33161e0684fa9d0b3571393f12b8045ab074b5556d673bf3665127e33bfd839f`)
    2. `paper/oz_gauge_annihilation.omp` (`x0=0x7fd159237f54bc82`, `root=0x61cb9fae5ba45dad`, `SHA-256: c6496ff93e2f6ccdda1ab6b7fb411440ec6e8ec734aafe46ac96b914a0b5e500`)
    3. `paper/oz_eigen_swarm.omp` (`x0=0x45f3c4d6a03b1c02`, `root=0xe785a7cf5ea7f66c`, `SHA-256: afbb138c4c68db230d37895d086dc5842aa8d768a0482a7fecfd5721cb315c93`)
    4. `paper/oz_zero_file_ring.omp` (`x0=0x4188cc887038cbb6`, `root=0x3d20d071da515d25`, `SHA-256: e2ab8b939ee216cfa31df249a146143d6d8d0f4871f88b9e70272ed58f15170b`)
    5. `paper/oz_mdl_reactor.omp` (`x0=0x196f39b8edf248ad`, `root=0x2608a9057ab8033c`, `SHA-256: 773fbb46d4411a3a34397675aa733889f4562b39d377e4b410947ad57e427508`)
- **Wolfram Ground-Truth Receipt (`math-check`):** `receipts/omega_zero_series_wolfram.md` (zero warnings, verbatim queries + outputs).
- **Lean 4 Kernel Proof Suite (`proofs/OmegaZeroSeriesProofs.lean`):** `17/17` theorems PASS on DGX Spark `~/.elan/bin/lean` and `lean` MCP (`0` warnings, `0 sorry`, `0 native_decide`, `9/17` axiom-free `[]`, `8/17` strictly within `[propext, Classical.choice, Quot.sound]`, `7/7` broken-model negative controls refuted).
- **PDFs & Manifests:** All 5 formal PDFs (`oz_mdl_crystal.pdf`, `oz_gauge_annihilation.pdf`, `oz_eigen_swarm.pdf`, `oz_zero_file_ring.pdf`, `oz_mdl_reactor.pdf`) compiled via `tectonic` and anchored in `paper/oz_SHA256SUMS.txt` (leaving existing `SHA256SUMS.txt` 100% untouched and `OK`).
- **Zenodo Live Permanent DOIs (`publish_oz_series.sh --paper all --prod --publish`, `30/30` artifacts published & HTTP 200 verified):**
  1. `oz_mdl_crystal`: DOI `10.5281/zenodo.24658916` — `https://zenodo.org/records/24658916` (`paper/oz_mdl_crystal.publication.json`, status `published`)
  2. `oz_gauge_annihilation`: DOI `10.5281/zenodo.24658920` — `https://zenodo.org/records/24658920` (`paper/oz_gauge_annihilation.publication.json`, status `published`)
  3. `oz_eigen_swarm`: DOI `10.5281/zenodo.24658930` — `https://zenodo.org/records/24658930` (`paper/oz_eigen_swarm.publication.json`, status `published`)
  4. `oz_zero_file_ring`: DOI `10.5281/zenodo.24658936` — `https://zenodo.org/records/24658936` (`paper/oz_zero_file_ring.publication.json`, status `published`)
  5. `oz_mdl_reactor`: DOI `10.5281/zenodo.24658940` — `https://zenodo.org/records/24658940` (`paper/oz_mdl_reactor.publication.json`, status `published`)
- **alphaXiv Live Publications (`alphaxiv_oz_series.sh --paper all --publish`, pure-OM-2 `omsci_alphaxiv` gated with `ai_disclosure`):**
  1. `oz_mdl_crystal`: `https://www.alphaxiv.org/abs/2611.mdl-crystal-resource-weighted-two-part-mdl` (`pdfId: 24a0d303-8f64-45ea-ae6c-fc4a6f6b74a4`)
  2. `oz_gauge_annihilation`: `https://www.alphaxiv.org/abs/2611.syntactic-gauge-annihilation-fp8-fingerprint` (`pdfId: a6466fd5-1da9-4ed1-a0df-5c24a1334e8c`)
  3. `oz_eigen_swarm`: `https://www.alphaxiv.org/abs/2611.eigen-swarm-proposed-l2-specialist-swarm` (`pdfId: 7f9af438-b51a-417a-8368-1f969e04c5e7`)
  4. `oz_zero_file_ring`: `https://www.alphaxiv.org/abs/2611.killing-the-file-wx-stencil-ring` (`pdfId: 5ac59ec3-d833-4bc7-a748-7e6a72ab6130`)
  5. `oz_mdl_reactor`: `https://www.alphaxiv.org/abs/2611.self-collapsing-mdl-reactor` (`pdfId: 976df535-a6eb-44b1-b464-7ed483678bc3`)
- **Referenced Public Endpoints:** `https://zenodo.org/records/24656943`, `https://github.com/drakestapleton/omega-helix`, `https://github.com/drakestapleton/omega-droids`, `https://github.com/drakestapleton/omega-refinery`.

```yaml
audit_metadata:
  lean_files_passed: 1
  lean_files_total: 1
  theorems_passed: 17
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (32 pure-OM-2 runtime negative controls + 5x 1-bit tamper rc=61 + cross-paper mismatch rc=61 + 10x unconfirmed LIVE0/PUBX0 rc=67 + 7 axiom-free Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_broken_greedy_misses_joint_optimum", refuted: true }
    - { name: "neg_ctrl_deg_2_18_violates_strict_bound", refuted: true }
    - { name: "neg_ctrl_fixed_public_probes_spoofable", refuted: true }
    - { name: "neg_ctrl_naive_weight_equality_false", refuted: true }
    - { name: "neg_ctrl_unversioned_decoder_silent_corruption", refuted: true }
    - { name: "neg_ctrl_broken_rwx_allows_simultaneous_wx", refuted: true }
    - { name: "neg_ctrl_untagged_16B_prefixes_24B", refuted: true }
```
