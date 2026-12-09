---
audit_metadata:
  paper_stem: su3_3grid_phys_matched_gevp_continuum
  audit_floor: "2026-11-28"
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  gpu_verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: full_workload
  payload_bytes: 95551488
  xid_delta: 0
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_1_unmatched_lag_bias (2-Grid)
    - neg_ctrl_2_unmatched_ape_diffusion (2-Grid)
    - neg_ctrl_3_raw_weight_transfer_breaks_invariance (2-Grid)
    - neg_ctrl_4_nonpositive_weight_beats_ground_state (2-Grid)
    - neg_ctrl_5_zero_corr_haar_trivial (2-Grid)
    - neg_ctrl_6_naive_se_underestimates_autocorr_var (2-Grid)
    - neg_ctrl_1_unmatched_grid3_lag_bias (Grid 3)
    - neg_ctrl_2_linear_ape_scaling_fails_diffusion (Grid 3)
    - neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails (Grid 3)
    - neg_ctrl_4_collinear_a2_extrapolation_singular (Grid 3)
    - neg_ctrl_5_o_a4_curvature_breaks_linear_identity (Grid 3)
    - neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state (Grid 3)
    - neg_ctrl_7_naive_se_underestimates_autocorr_var (Grid 3)
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_3grid_phys_matched_gevp_continuum` (Paper #574)

- **Date:** 2026-12-09
- **Publication Status:** `PRE_PUBLISH_AUDIT` (awaiting `@verifier` approval before minting live Zenodo DOI via `publish_bundle.sh --zenodo-only`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)
  - Wave 8 GB10 GPU Dual-Cliff (Paper #572): `10.5281/zenodo.24974107` (https://zenodo.org/records/24974107)
  - Wave 4 Continuum OS Mass-Gap Bridge (Paper #568): `10.5281/zenodo.24964840` (https://zenodo.org/records/24964840)

## 1. Execution Scope & Live GB10 Hardware Telemetry (`FULL_WORKLOAD_GPU_PASS`)
- **GPU Scope Verdict:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=full_workload`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=PID_POST=201107`, `POST_TEST_VEC_RC=0`, `nvdisasm -b SM121` `0` invalid opcodes).
- **Live 48-SM Blackwell GB10 (SM121) Zero-CUDA VFIO v6 Workloads (`10,800` total live gauge configurations, `76` balanced HOT/COLD Markov chains):**
  - **2-Grid + Haar Ensemble (`experiments/su3_4d_phys_matched_gevp/`, `8,800` configs, `60` chains):** Grid 1 (`L=12`, $\beta=5.85$, `4,000` cfgs), Grid 2 (`L=18`, $\beta=6.0754$, `4,000` cfgs), Haar null control (`L=12`, $\beta=0.0$, `800` cfgs); `lattice_shape=18^4x4_links`, `payload_bytes=30233088` (`28.83 MiB` per full `18^4` field), `DMESG_BASE=94`, `DMESG_AFTER=94`, `XID_DELTA=0`.
  - **Grid 3 Blind Refinement Ensemble (`experiments/su3_4d_grid3_blind/`, `2,000` configs, `16` chains):** Grid 3 (`L=24`, $\beta=6.2662$, `2,000` cfgs); `lattice_shape=24^4x4_links`, `payload_bytes=95551488` (`91.12 MiB` per full `24^4` field), `DMESG_BASE=0`, `DMESG_AFTER=0`, `XID_DELTA=0`.
- **Nodes Verified (3-Node Bit-Exact Capsule Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `omega-inspector`, CPU-only capsule replay; prior GPU generation verified on live 48-SM SM121 VFIO v6)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc` + `omega-inspector`)
- **Open Mathematical Boundaries (No Overclaiming):** This paper establishes a physically matched 3-grid lattice GEVP benchmark, blind zero-shot cross-grid eigenvector transfer (`G1 -> G2`, `G1 -> G3`, `G2 -> G3`), and a 3-point finite-spacing continuum extrapolation ($a_3^2 = 0.015162\,r_0^2 > 0$, $\mathrm{dof} = 1$, $r_0 m_{\mathrm{cont}} = 3.577 \pm 0.587$). It does **not** claim to prove the analytical Clay Millennium $a \to 0$ continuum Yang--Mills mass gap, which remains explicitly OPEN.

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- `experiments/su3_4d_grid3_blind/raw_logs/su3_3grid_phys_matched_live_bundle.txt` (`50,969` bytes, `711` lines, SHA-256 `9f029b6f0bb6c0882c496de3d35e1abc1f640002ebb0bac4ba43f09235c77874`): verbatim concatenation of both GB10 VFIO telemetry receipts, selftests, Haar/G1/G2/G3 train & evaluation logs, and all 4 live pure-`OM-2` `su3_continuum_extrap3.om` extrapolations.
- `src/omsci_su3_3grid_phys_matched_gevp_continuum.om` (SHA-256 `ba2d6b5e767f451111de08c0d89b6db3be044b1df746aa80b39a7970c524caf3`):
  - `omega-inspector scan --strict --json` (`omega_inspector_witness.json`): `rc=0 CLEAN`, `functions=78`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `call_cycles=0`.
  - `src/omsci_literal_audit_gate.om` (`literal_audit_gate.txt`): `AUDIT_PASS` (`rc=0`, `audited_fns=52`, `live_checked=27`, `dyn_odec_prints=26`, `0` flags, zero hardcoded summary literals).
  - Live FIPS 180-4 SHA-256 matches `9f029b6f0bb6c0882c496de3d35e1abc1f640002ebb0bac4ba43f09235c77874`; `8/8` adversarial mutation tests PASS (`mutation_tests.txt`, including live stdout/digest perturbation on Mutation 1 and fail-closed `trap 108` on Mutations 2--8); 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS.
- `src/omsci_su3_3grid_phys_matched_gevp_continuum_publish.om` (SHA-256 `e1c1c6807fafa1a2454aab99d510dcbc269ea95d1c284a6e9880ca6d3b5d29fb`):
  - `omega-inspector scan --strict --json` (`omega_inspector_publish.json`): `rc=0 CLEAN`, `functions=20`, `max_regs=11`, `reg_warn=0`, `reg_over=0`, `spill_regs=0`.
  - `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_3grid_phys_matched_gevp_continuum.tex` `7b52fd41...`, `.zenodo.json` `1edf1214...`, `.cff` `0913905e...`); 1-bit tamper fails closed (`rc=61`, 0 bytes emitted); `tectonic` PDF build (`paper/su3_3grid_phys_matched_gevp_continuum.pdf`, `104,952` bytes, SHA-256 `34f3704c0a9a441fbe34c723ec109a3df131c1404c6099801370aa796b8c1944`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`; solo-author voice audit (`0` plural pronouns).
- `paper/su3_3grid_phys_matched_gevp_continuum.omp` (`672`-byte OMSC01 capsule): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`MacBook`, `Spark`, `Pi 5`), `omh08_x0=0xc337e2c02f607fef`, `root_digest=0x9147a21ee716b52e`, 3-node SHA-256 `e8baa482b228d68221dda88655bab39b4d88007128abe384163fc168bc641f82`, 1-bit tamper fails closed (`rc=61` in both `VERI` mode and `omega-inspector`).

## 3. Dual Lean 4 Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- **2-Grid Physically Matched GEVP Law** (`experiments/su3_4d_phys_matched_gevp/proofs/Su3PhysMatchedGevpLaw.lean`, SHA-256 `26ea5556eb835e155ae59c0253936a7914785d8a78c9720fb6fcab96c127e6b0`):
  - Verified with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings).
  - `63/63` audited theorems (`57` core theorems + `6` `neg_ctrl_*` broken-model negative controls): `0 sorry`, `0 native_decide`, **zero `Classical.choice`** (`58/63` depend on `[]` — no axioms — and `5/63` depend strictly on `[propext]`).
- **Grid 3 Blind Transfer & 3-Point Continuum Extrapolation Law** (`proofs/Su3Grid3BlindTransferLaw.lean`, SHA-256 `08fa43fadb48155d13696f2a188a7feb6f217831ee62dde8620587ec2bf1a5bb`):
  - Verified with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings).
  - `59/59` audited theorems (`52` core theorems + `7` `neg_ctrl_*` broken-model negative controls): `0 sorry`, `0 native_decide`, standard Lean 4 core axioms only (`50/59` depend on `[]`, `5/59` on `[propext]`, `1/59` on `[propext, Quot.sound]`, `3/59` on `[propext, Classical.choice, Quot.sound]`).
- **Combined Totals:** `122/122` audited Lean 4 theorems, `13` formal broken-model negative controls refuted (`PASS`), `16` runtime capsule negative controls (`PASS`), `8/8` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`13` Formal Lean 4 + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_1_unmatched_lag_bias` | Unmatched raw GEVP lag ($t_1 = 2$ on Grid 2 instead of $t_1 = 3$) claimed scaling-invariant | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (distorts physical lag $t_1 a$ by $2/3\times$) |
| `neg_ctrl_2_unmatched_ape_diffusion` | Linear APE step scaling ($n_{\mathrm{APE}} \propto s$) claimed to preserve diffusion radius $R_d$ | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (requires quadratic $n_{\mathrm{APE}} \propto s^2$) |
| `neg_ctrl_3_raw_weight_transfer_breaks_invariance` | Unnormalized raw eigenvector transfer claimed invariant under basis rescaling | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (scale-dependent without $v^\top C(t_0) v$ normalization) |
| `neg_ctrl_4_nonpositive_weight_beats_ground_state` | Nonpositive spectral weights claimed to obey variational lower bound | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (negative weights violate positivity & beat ground state) |
| `neg_ctrl_5_zero_corr_haar_trivial` | Haar $\beta = 0$ zero-correlator ensemble claimed to exhibit physical glueball mass signal | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (Haar null yields zero signal; live run `NO_SIGNAL_REJECTED`) |
| `neg_ctrl_6_naive_se_underestimates_autocorr_var` | Naive unblocked standard error claimed valid under Markov autocorrelation $\tau_{\mathrm{int}} > 1/2$ | `Su3PhysMatchedGevpLaw.lean` | `REFUTED` (strictly underestimates true variance; block jackknife required) |
| `neg_ctrl_1_unmatched_grid3_lag_bias` | Unmatched raw GEVP lag on Grid 3 ($t_1 = 2$ instead of $t_1 = 4$ at $s=2$) claimed scaling-invariant | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (halves physical lag $t_1 a$) |
| `neg_ctrl_2_linear_ape_scaling_fails_diffusion` | Linear APE step scaling ($2\times$ instead of $4\times$ at $s=2$) claimed diffusion-matched on Grid 3 | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (under-diffuses $R_d^2$ by $2\times$) |
| `neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails` | Unnormalized raw weight transfer $G_1 \to G_3$ claimed scale-invariant | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (breaks $C_1(t_0)$ metric invariance) |
| `neg_ctrl_4_collinear_a2_extrapolation_singular` | Collinear / identical $a_k^2$ spacings claimed to yield well-posed linear $a^2 \to 0$ slope | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (normal-equation determinant vanishes identically) |
| `neg_ctrl_5_o_a4_curvature_breaks_linear_identity` | Nonzero $O(a^4)$ curvature claimed zero-residual under linear $a^2$ fit | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (nonzero $c_2 a^4$ induces nonzero residual at $a \to 0$) |
| `neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state` | Nonpositive weights on Grid 3 GEVP claimed to satisfy spectral variational bound | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (counterexample beats ground-state effective mass) |
| `neg_ctrl_7_naive_se_underestimates_autocorr_var` | Naive unblocked SE on Grid 3 Markov chains claimed unbiased under $\tau_{\mathrm{int}} > 1/2$ | `Su3Grid3BlindTransferLaw.lean` | `REFUTED` (strictly underestimates autocorrelated variance) |
