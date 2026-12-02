# Track 1 (STABFID-6B) Verification Receipt (`holon_stabfid6b`)

```yaml
audit_metadata:
  paper_stem: holon_stabfid6b
  zenodo_doi: "10.5281/zenodo.24754277"
  zenodo_concept_doi: "10.5281/zenodo.24754276"
  zenodo_url: "https://zenodo.org/records/24754277"
  author: "Stapleton, M. Drake"
  orcid: "0009-0002-6890-7111"
  license: "Apache-2.0 WITH LLVM-exception"
  agpl_quarantine: "clean-room Pure OM-2 from public mathematical spec STABFID6B_PREREG.md only; zero AGPL code copied"
  capsule_path: "paper/holon_stabfid6b.omp"
  capsule_bytes: 672
  capsule_sha256: "1ef3993bb37c58dea43672bb2546e86a10e57cba42c5e0c038bdd49316ca58f3"
  omh08_x0: "0xdcbf2a5c6afbb8f6"
  root_digest: "0x8aa906118f325a13"
  cross_platform_parity: "BIT_EXACT_MATCH (Apple Silicon a64macos == DGX Spark aarch64)"
  lean4:
    file: "proofs/HolonStabfid6bLaw.lean"
    version: "4.36.0"
    theorem_count: 19
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: neg_ctrl_dropped_state_count
        description: "PB2: dropping 1 stabilizer state yields 36719 != 36720"
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_chain_above_quarter_false
        description: "BBCCGH 4-qubit upper product c1*c2*c3*c4 < 1, proving window [0.23636, 0.25) is open"
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_stabilizer_not_below_quarter
        description: "PB3: stabilizer state |0000> has F0=1 and is rejected by certBelowQuarter"
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_f4_not_below_quarter
        description: "PB3: magic product state |F>^4 has F0 > 0.38689 and is rejected by certBelowQuarter"
        refuted: true
        status: REFUTED_AS_EXPECTED
      - name: neg_ctrl_tamper_changes_cert
        description: "Boundary tamper flip 24999/100000 vs 25000/100000"
        refuted: true
        status: REFUTED_AS_EXPECTED
  gpu:
    device: "NVIDIA GB10 SM121 (48 SMs, 384 warps, 12,288 threads, VFIO slice 0x08000000)"
    verdict: FULL_WORKLOAD_GPU_PASS
    workload_kind: gemm
    payload_bytes: 524288
    gemm_shape: "8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128"
    peak_tflops: 987.598
    peak_pflops: 0.987
    total_tflops_executed: 230.897
    nvidia_mods: 0
    xid_delta: 0
    vfio_daemon_pid_untouched: 105072
```

## 1. Scientific Findings (`STABFID-6B`)

- **Question:** Does any 4-qubit pure state $|\phi\rangle \in \mathbb{C}^{16}$ have stabilizer fidelity $F_0(\phi) = \max_{s \in \mathcal{S}_4} |\langle s|\phi\rangle|^2 < 1/4$ (which by BBCCGH Theorem 5 and Lemma 11 yields a non-aligned state and an 8-qubit multiplicativity violation)?
- **Exact Enumeration & Projective 3-Design Verification:** `src/omsci_holon_stabfid6b.om` enumerates all `36,720` four-qubit stabilizer states as `4,320` orthonormal FWHT groups (`16 + 240 + 1,120 + 1,920 + 1,024`) and verifies the exact projective 3-design moments $\sum_s p_s = 2295$, $\sum_s p_s^2 = 270$, $\sum_s p_s^3 = 45$ on $|0000\rangle$.
- **20-Core Grace Search (`src/omsci_holon_stabfid6b_20core.om`):** `2,200` deeply polished multi-family starts (`1,200` in Campaign 1 + `1,000` in Campaign 2 across Flat-Pauli $\sum \langle P \rangle^4$ / $\sum \langle P \rangle^8$, Haar, $R$-B2 phase polynomials, and perturbed Higuchi-Sudbery / Gour-Wallach states).
- **Verdict:** **NO VIOLATOR FOUND ($F_0 < 1/4$ not certified).** Honest certified interval: **`[0.23636, 0.32869]`** (evidence, not a proof that every 4-qubit state is aligned).
  - **Extremal $\mathbb{Z}[i]^{16}$ Witness $v^*$ (`fam=3` $R$-B2, `seed=8043`, `D=16384`):**
    Exact $F_0(v^*) = 1{,}411{,}230{,}184 / 4{,}293{,}576{,}048 \approx 0.328684106$ (`D=4096`: $88{,}122{,}645 / 268{,}015{,}728 \approx 0.328796545$), strictly below $|F\rangle^{\otimes 4}$ ($0.386894534$) and $|T\rangle^{\otimes 4}$ ($0.530790042$).
  - **Flat-Pauli Witness $v_{\mathrm{flat}}$ (`fam=2` Haar, `seed=2033`, `D=16384`):**
    Breaks BBCCGH's necessary Pauli flatness threshold with $\max_{P \neq I} |\langle P \rangle| = 0.401174764 < \sqrt{2} - 1 \approx 0.414213562$, while still obeying $F_0(v_{\mathrm{flat}}) = 1{,}462{,}782{,}436 / 4{,}293{,}733{,}280 \approx 0.340678462 > 1/4$.

## 2. Gate & Negative-Control Summary

| Gate / Control | Tool / File | Result |
|---|---|---|
| Static scan (`--strict`) | `omega-inspector scan --strict src/omsci_holon_stabfid6b.om` | `rc=0 CLEAN` (`max_regs=11, reg_over=0`) |
| Static scan (`--strict`) | `omega-inspector scan --strict src/omsci_holon_stabfid6b_publish.om` | `rc=0 CLEAN` (`max_regs=11, reg_over=0`) |
| Static scan (`--strict`) | `omega-inspector scan --strict src/omsci_holon_stabfid6b_sm121_1pflop.om` | `rc=0 CLEAN` (`max_regs=12, reg_over=0`) |
| Capsule verify & tamper | `omega-inspector verify-capsule paper/holon_stabfid6b.omp` | `rc=0 PASS`; 1-bit tamper `rc=61` |
| Cross-platform parity | MacBook `a64macos` vs DGX Spark `aarch64` | `BIT_EXACT_MATCH` (`1ef3993b...ca58f3`) |
| Runtime negative controls | PB1 planted hole, PB2 drop-1, PB3 `|0000>`, `|T>^4`, `|F>^4`, `|HS>`, witness tamper, `rc=61`, `rc=64` | `ALL PASS` |
| Lean 4.36.0 proof | `proofs/HolonStabfid6bLaw.lean` | `19/19 PASS` (`0 sorry`, `0 native_decide`, standard core axioms) |
| Live GB10 SM121 GPU | `src/omsci_holon_stabfid6b_sm121_1pflop.om` (`slice=0x08000000`) | `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `987.598 TFLOP/s`, `XID_DELTA=0`, `nvidia_mods=0` |
| PDF typography & voice | `tectonic` + pronoun lint on `paper/holon_stabfid6b.tex` | `OVERFULL_HBOX=0`, `PLURAL_PRONOUN_COUNT=0` |

## 3. References & Verified URLs

- Live Zenodo preprint: https://zenodo.org/records/24754277 (DOI `10.5281/zenodo.24754277`, Concept DOI `10.5281/zenodo.24754276`)
- Mathematical specification: https://raw.githubusercontent.com/CIRISAI/CIRISHolon/main/conformance/rank/STABFID6B_PREREG.md
- Repository mirror: https://github.com/drakestapleton/omega-principia
- Interplane repository: https://interplane.io/drakestapleton/omega-principia
