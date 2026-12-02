---
audit_metadata:
  track: "Track 3: Clock-Free Causal Lightcone, 2-Group Orbit Obstruction & 4D SU(2)/SU(3) Lattice Gauge"
  date_utc: "2026-12-02"
  license: "Apache-2.0 WITH LLVM-exception"
  agpl_quarantine: "CLEAN (zero files or code copied from CIRISAI/CIRISHolon; public numbers read only from LORENTZ2_RESULTS.md, GENERATIONS1_RESULTS.md, LINKS1_RESULTS.md)"
  zero_gcc_pure_om2: true
  lean4:
    file: "proofs/HolonLorentzGaugeLaw.lean"
    version: "Lean 4.36.0"
    theorem_count: 18
    positive_theorems: 13
    negative_controls: 5
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: neg_ctrl_split_step_breaks_axis_symmetry
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_galilean_shear_breaks_lightcone
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_2group_orbit3_refuted
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_abelianized_casimir_misses_nonabelian
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_perimeter_law_zero_creutz
        refuted: true
        status: REFUTED_AS_EXPECTED
  gpu:
    status: NOT_RUN
    reason: "Peer lane bcg-tr-35b held an active GPU CLAIM on Spark in nvidia.ko mode (2026-12-02T15:18:17Z); /tmp/omega_vfio_kern.shm absent. Live GB10 VFIO execution deferred respectfully without interfering with active CLAIM or PID 105072."
    binary_compiled_static_aarch64: "src/omsci_holon_lorentz_gauge_sm121_1pflop.om"
    slice_assigned: "0x0A000000"
  capsule:
    path: "paper/holon_lorentz_gauge.omp"
    bytes: 672
    omh08_x0: "0x645a8343bb67ac36"
    root_digest: "0xa2e53bafe31e726a"
    sha256_macbook_a64macos: "c0b1f3e1420b8d8d6a435af22b27831f9e88b316a0289eb9b66c5d90d21b7dea"
    sha256_spark_aarch64: "c0b1f3e1420b8d8d6a435af22b27831f9e88b316a0289eb9b66c5d90d21b7dea"
    bit_exact_2node_parity: true
    redteam_controls_passed: "6/6 (rc=61..66)"
---

# Track 3 Verification Receipt: Clock-Free Causal Lightcone, 2-Group Orbit Obstruction & 4D SU(2)/SU(3) Lattice Gauge

## 1. Static & Capsule Hygiene (`omega-inspector`)
All four first-party Pure Seeded `OM-2` files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`, contain zero C/`.h`/`gcc`/Python/Wolfram code, and pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`):

| Source File | `scan --strict` Verdict | Functions | Max Regs | `reg_over` | `zeon_retry_trap` |
|---|---|---:|---:|---:|---:|
| `src/omsci_holon_lorentz_gauge.om` | `CLEAN` (`rc=0`) | 94 | 13 | 0 | 0 |
| `src/omsci_holon_lorentz_gauge_20core.om` | `CLEAN` (`rc=0`) | 57 | 12 | 0 | 0 |
| `src/omsci_holon_lorentz_gauge_sm121_1pflop.om` | `CLEAN` (`rc=0`) | 50 | 12 | 0 | 0 |
| `src/omsci_holon_lorentz_gauge_publish.om` | `CLEAN` (`rc=0`) | 16 | 11 | 0 | 0 |

- `omega-inspector verify-capsule paper/holon_lorentz_gauge.omp`: `rc=0 PASS`, `omh08_x0=0x645a8343bb67ac36`, `root_digest=0xa2e53bafe31e726a`.
- 2-Node bit-exact `.omp` parity:
  - Apple Silicon MacBook (`a64macos`): `c0b1f3e1420b8d8d6a435af22b27831f9e88b316a0289eb9b66c5d90d21b7dea`
  - DGX Spark Grace (`aarch64` static ELF): `c0b1f3e1420b8d8d6a435af22b27831f9e88b316a0289eb9b66c5d90d21b7dea`
- Publisher fail-closed 1-bit tamper test: `rc=61` (`ERR_TAMPER`).

## 2. Lean 4.36.0 Formal Proof Receipt
- File: `proofs/HolonLorentzGaugeLaw.lean`
- Oracle: Spark `~/.elan/bin/lean` (`Lean version 4.36.0`)
- Result: **18/18 theorems proved** (13 positive + 5 broken-model negative controls), `0 sorry`, `0 native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, `5/5` broken-model negative controls refuted (`REFUTED_AS_EXPECTED`).

## 3. Physics & 20-Core Grace ARMv9 Results (`556 ms`, 720 `4^4` Configs)
- **Pillar I (Fixed Cubic Split-Step vs. Clock-Free Lightcone):** `4,096` BZ modes + `4,096` Minkowski lattice events under infinite-order integer Lorentz boost $\Lambda \in SO^+(1,3;\mathbb{Z})$ ($\cosh\eta = 3$): `q_diffs=0`, `cone_flips=0`, `s3_spread=0`, Galilean shear negative control `Q=-3`.
- **Pillar II (3-Generation Obstruction & $S_3/A_4$):** Order-64 2-group admits `0` size-3 orbits ($3 \nmid 2^k$); $S_3$ symmetric Brillouin zone admits `2` uniform-chirality triplets ($1+3+3+1$); tetrahedral $A_4/\mathbb{Z}_3$ causal crown $S_4 \subset \mathbb{Z}^{1,3}$ has `0/64` causal-order diffs and `2` exact size-3 causal orbits ($1+3+1+3$).
- **Pillar III (4D $4^4$ Zero-Float `Q16.16` $SU(2)$ & $SU(3)$ on 20-Core Spark Grace):**
  - $SU(2)$ ($\beta=1.6, 2.0, 2.2$; 160 configs each): $\chi(2,2) = 0.8620 \pm 0.0871$, $0.3904 \pm 0.0431$, $0.2442 \pm 0.0236$ (all $> 2\text{-SE}$).
  - $SU(3)$ ($\beta=3.6, 4.5, 5.2$; 80 configs each, Cabibbo–Marinari + integer Gram–Schmidt): $\chi(2,2) = 1.2010 \pm 0.2787$, $0.4939 \pm 0.0349$, $0.2073 \pm 0.0148$ (all $> 2\text{-SE}$).
  - Local gauge transformation invariance across all 256 sites: `gdiff <= 4` Q16 LSBs ($6.1\times 10^{-5}$) for $SU(2)$ and `gdiff <= 9` Q16 LSBs ($1.4\times 10^{-4}$) for $SU(3)$.
- **Live GB10 VFIO Status:** `NOT_RUN` (peer lane `bcg-tr-35b` held active GPU `CLAIM` in `nvidia.ko` mode; `/tmp/omega_vfio_kern.shm` absent; `src/omsci_holon_lorentz_gauge_sm121_1pflop.om` compiled cleanly to static AArch64 ELF and passed `omega-inspector scan --strict`).

## 4. Manuscript & Public Repository Links
- `paper/holon_lorentz_gauge.pdf` (`tectonic` `OVERFULL_HBOX: 0`, solo-author `I/my/me` check: `0` plural pronouns).
- Live Zenodo DOI: `10.5281/zenodo.24754384` (Concept DOI `10.5281/zenodo.24754383`): https://zenodo.org/records/24754384
- Canonical repository: https://github.com/drakestapleton/omega-principia
