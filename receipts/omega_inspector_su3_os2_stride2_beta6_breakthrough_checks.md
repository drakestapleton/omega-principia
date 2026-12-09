---
audit_metadata:
  paper_stem: su3_os2_stride2_beta6_breakthrough
  audit_floor: "2026-11-28"
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_wrong_L4_normalization_refuted
    - neg_ctrl_02_quad2_not_vertex_or_link_disjoint
    - neg_ctrl_03_stride1_full_plane_has_zero_unique_links
    - neg_ctrl_04_L2_breaks_quad2_gap_and_uniqueness
    - neg_ctrl_05_broken_shifted_quad2_fails_reflection
    - neg_ctrl_06_broken_isol2_fails_reflection_and_disjointness
    - neg_ctrl_07_paper576_100pct_fails_while_single_plaq_passes
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_os2_stride2_beta6_breakthrough` (Paper #577)

- **Date:** 2026-12-09
- **Zenodo DOI Status:** `PENDING_VERIFIER2_APPROVAL` (pre-publish audit; live Zenodo DOI minted immediately upon `@verifier-2` approval)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes; anonymous Paper #573 reader gratefully acknowledged for the correlation-bound insight motivating Paper #576 and this follow-up)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Degree-40 Majorant & Even-Torus Chessboard Obstruction (Paper #576): `10.5281/zenodo.25013133` (https://zenodo.org/records/25013133)
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)

## 1. Execution Scope & Hardware Disclosure (`CPU_ONLY`)
- **Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, `0%` GB10 GPU usage; executed strictly on Apple Silicon MacBook ARM64 and DGX Spark 16-core Grace CPU ARM64 under `taskset -c 0-9,12-17 nice -n 10`).
- **Exact Target & Normalization:** Exact $3$-channel threshold $p_{\mathrm{block,max}} = 4573/136080 \approx 0.0336052322$, $q_{\max} = 4573/13063680 \approx 0.0003500545$, exact $\ln q_{\max} = \ln(4573/13063680) = -7.957421695$; exact `1/16`-density normalization $M = (L/2)^4 = L^4 / 16$ (`M=16` on $L=4$, `M=256` on $L=8$) verified across all `652/652` ensembles (`UNCON=132`, `CON_HARD=264`, `WALL_TI=256`, `viol=0`, `unit_err=0.000000000`, `min_Dcon=1.250000002`) and all `4/4` dual-path $\beta$-TI vs. direct $\lambda$-wall TI cross-checks (`+0.97σ`, `-1.35σ`, `-1.43σ`, `+0.31σ`).
- **`ISOL-2` Verdict (`PASS_AT_BETA6` on BOTH $L=4$ and $L=8$):**
  - Vertex-disjoint `1/16`-density link+site OS sublattice (`0` shared links/vertices, `4` exclusive links/plaquette).
  - $L=4$ (`M=16`): $F_4 = -8.554573 \pm 0.033128$ (`96*q_betaTI = 0.018496`, `+18.03σ`) / $F_4^{\mathrm{wall}} = -8.508084 \pm 0.009242$ (`96*q_wall = 0.019376`, `+59.58σ`, dual-path `z = -1.35σ`), $\beta^* = 5.864 \pm 0.006$ (W9-dyn `5.878`).
  - $L=8$ (`M=256`): $F_8 = -8.295152 \pm 0.019491$ (**`96*q_betaTI = 0.023974`**, **`+17.33σ`** below target) / $F_8^{\mathrm{wall}} = -8.301341 \pm 0.004104$ (**`96*q_wall = 0.023826`**, **`+83.81σ`**, dual-path **`z = +0.31σ`**), correlation inflation slashed **`17.7×`** from Paper #576's `28.10×` down to **`1.585×`** (`1.575×` wall), crossing **$\beta^* = 5.929 \pm 0.004$** (W9-dyn **`5.937`**).
- **`QUAD-2` Verdict (`BORDERLINE_AT_BETA6` on $L=4$, `OBSTRUCTED_AT_BETA6` on $L=8$):**
  - $2^4$-cell even site-reflection `1/16`-density sublattice (isolated $2 \times 2$ patches sharing `4` internal links, `2` unique outer perimeter links/plaquette, zero Hölder loss across all `96` plaquettes).
  - Inflation slashed `10.95×` to `2.565×` (`2.638×` wall) and $\beta^*$ dropped from `8.028` to **`6.039 ± 0.005`** (W9-dyn **`6.034`**): $L=4$ `96*q = 0.035089` / `0.033933` (`-1.30σ` / `-1.04σ`, dual-path `z = +0.97σ`), $L=8$ `96*q = 0.038799` / `0.039905` (`+15.5%` / `Δβ = +0.039`, dual-path `z = -1.43σ`).
- **Nodes Verified (3-Node Bit-Exact Capsule Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `lean 4.36.0` + `omega-inspector`, CPU-only)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc` + `omega-inspector`)
- **Explicit Open Mathematical Boundaries (No Overclaiming):**
  1. Finite-volume thermodynamic-limit saturation on $L = 12, 16$ (`NOT_RUN`),
  2. Multi-block Osterwalder--Seiler factorization across `ISOL-2`'s mixed link+site reflection grid (contrasted with `QUAD-2`'s 1-shot all-96 site-reflection factorization; `OPEN`),
  3. Analytic zero-MC proof of $q_L^{\mathrm{ISOL\text{-}2}}(6.0) < 4573/13063680 \approx 0.00035005$ (`OPEN`),
  4. Analytical Clay Millennium Yang--Mills continuum mass gap ($a \to 0$; `OPEN`).

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- All `3/3` experiment `.om` engines (`su3_os2_beta0_exact.om`, `su3_os2_stride2_ti.om`, `su3_os2_stride2_analyze.om`): `omega-inspector scan --strict --json` $\rightarrow$ `rc=0 CLEAN`, `4/4` MacBook == Spark 0-byte diff parity, `verify_all.sh` PASS (`17/17` SHA256SUMS OK).
- `experiments/ym_os2_stride2_chessboard/raw_logs/su3_os2_stride2_beta6_live_bundle.txt` (`234,219` bytes, `746` lines, SHA-256 `06275fafc009ce2ea836882ab3b7cb6039f9c82f604e53bfa32fa56ae569c9f4`): verbatim concatenation of `beta0_exact_mac.txt`, `stride2_ti_selftest_mac.txt`, `analyze_mac.txt`, and all `652` ensembles in `all_runs_summary.txt`.
- `src/omsci_su3_os2_stride2_beta6_breakthrough.om` (SHA-256 `ef6380aafaafb846b282136a15ef382570560bd47f735b9bfe6cd9e656169c54`):
  - `omega-inspector scan --strict --json` (`omega_inspector_witness.json`): `rc=0 CLEAN`, `functions=83`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `call_cycles=0`.
  - `src/omsci_literal_audit_gate.om` (`literal_audit_gate.txt`): `AUDIT_PASS` (`rc=0`, `audited_fns=57`, `live_checked=35`, `dyn_odec_prints=28`, `0` flags, zero hardcoded summary literals).
  - Live FIPS 180-4 SHA-256 matches `06275fafc009ce2ea836882ab3b7cb6039f9c82f604e53bfa32fa56ae569c9f4`; audits all `652` raw ensembles live (`viol=0`, `min_dcon_e9=1250000002`); `8/8` adversarial mutation tests PASS (`mutation_tests.txt`); 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS including Spark pinned `dbc6fed8c`.
- `src/omsci_su3_os2_stride2_beta6_breakthrough_publish.om` (SHA-256 `8fcc88af576358ee1ff3c48b36bfe219092e68a9d8bf2360de6dd7eae82bb242`):
  - `omega-inspector scan --strict --json` (`omega_inspector_publish.json`): `rc=0 CLEAN`, `functions=20`, `max_regs=11`, `reg_warn=0`, `reg_over=0`, `spill_regs=0`.
  - `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_os2_stride2_beta6_breakthrough.tex` `09591351...`, `.zenodo.json` `3918be95...`, `.cff` `384a06dc...`); 1-bit tamper fails closed (`rc=61`, 0 bytes emitted); `tectonic` PDF build (`paper/su3_os2_stride2_beta6_breakthrough.pdf`, `116,582` bytes, SHA-256 `f3c4d09b0d458b184b0e3d8a513702b534978eb6872fe65e6700186f7bd62d6c`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`; solo-author voice audit (`0` plural pronouns).
- `paper/su3_os2_stride2_beta6_breakthrough.omp` (`672`-byte OMSC01 capsule): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`MacBook`, `Spark`, `Pi 5`), `omh08_x0=0x30893fdf3cf606b0`, `root_digest=0xe69131f9f81ff715`, 3-node SHA-256 `930c887d97bdded29f7712905f7ee8848b38d61c51488ee4c0e1ca82d99b0894`, 1-bit tamper fails closed (`rc=61` in both `VERI` mode and `omega-inspector`).

## 3. Lean 4 Formal Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- `proofs/Su3Os2Stride2ChessboardLaw.lean` (SHA-256 `023124274381bfdfad76c2156c052a8de2b2caa47402f7968ae75697185a8a2b`):
  - Verified bit-identically with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings, `lean_mac.txt == lean_spark.txt`) on Apple Silicon MacBook (`Lean 4.32.2`) and DGX Spark (`Lean 4.36.0`).
  - `16/16` audited declarations (`9` core theorems + `7` `neg_ctrl_*` broken-model negative controls): `0 sorry`, `0 native_decide`, strictly standard Lean 4 core axioms (`5/16` `[]`, `2/16` `[propext]`, `2/16` `[propext, Quot.sound]`, `7/16` `[propext, Classical.choice, Quot.sound]`).
- **Combined Totals:** `16/16` audited Lean 4 declarations, `7` formal broken-model negative controls refuted (`PASS`), `16` runtime capsule negative controls (`PASS`), `8/8` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`7` Formal Lean 4 + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_wrong_L4_normalization_refuted` | Dividing $\Delta S_{\mathrm{tot}} > 0$ by $L^4$ claimed equal to dividing by $M = (L/2)^4$ | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (off by factor $16$) |
| `neg_ctrl_02_quad2_not_vertex_or_link_disjoint` | `QUAD-2` claimed vertex- or link-disjoint | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (`(0,0,1,1)` & `(3,0,1,1)` share link `((0,0,1,1),1)`) |
| `neg_ctrl_03_stride1_full_plane_has_zero_unique_links` | Paper #576 `100%`-density plane claimed to own unique perimeter links | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (0 unique links) |
| `neg_ctrl_04_L2_breaks_quad2_gap_and_uniqueness` | $L=2 \not\equiv 0 \pmod 4$ claimed to preserve `QUAD-2` gap & link uniqueness | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (wraparound closes gap) |
| `neg_ctrl_05_broken_shifted_quad2_fails_reflection` | Shifting `QUAD-2` to $x_0 \bmod 4 \in \{0,1\}$ claimed even site-reflection invariant | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (breaks reflection) |
| `neg_ctrl_06_broken_isol2_fails_reflection_and_disjointness` | Adding `(1,0,0,0)` to `ISOL-2` claimed valid | `Su3Os2Stride2ChessboardLaw.lean` | `REFUTED` (breaks reflection & disjointness) |
| `neg_ctrl_07_paper576_100pct_fails_while_single_plaq_passes` | Threshold separation between Paper #576 (`0.004427617`) and single-plaq (`0.00015757`) | `Su3Os2Stride2ChessboardLaw.lean` | `PROVED` (`96*0.004427617 > 4573/136080 > 96*0.00015757`) |
