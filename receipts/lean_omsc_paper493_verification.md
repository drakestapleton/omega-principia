---
audit_metadata:
  artifact_kind: lean4_formal_proof_receipt
  date_utc: "2026-12-07"
  author: "Stapleton, M. Drake (ORCID 0009-0002-6890-7111)"
  lean_toolchains:
    - "MacBook arm64-apple-darwin24.6.0: Lean 4.32.2 (f3b06c705e6c85f5314019d5d3baab0fec5b580c)"
    - "MacBook arm64-apple-darwin24.6.0: Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)"
    - "DGX Spark aarch64-unknown-linux-gnu: Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  mathlib_dependency: false
  broken_model_controls:
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_1_15p_wraparound_witness
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "15-prime bank collides x=1 vs y=1-M_15 inside K=64 uncancelled 53-bit range and crtSignedPairs wraps around."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_2_duplicate_prime_breaks_coprimality
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Replacing 73 with duplicate 241 violates pairwiseCoprime and yields colliding x=0, y=M_16 inside (-M_dup/2, M_dup/2)."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_3a_universal_single_residue_corruption
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Universal theorem: any single-channel nonzero residue perturbation r % p != r' % p strictly changes crtSignedPairs."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_3b_17p_1bit_residue_corruption
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Concrete 17-prime +1 residue tamper on channel p=241 corrupts CRT recovery of x=1."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_4_bf16_257_loses_lsb
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "BF16 rounds 257 -> 256 != 257 and 257 is provably unrepresentable (not IsExactFloatNat 8 257)."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_5_fp32_2pow24_plus1_loses_lsb
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "FP32 rounds 2^24+1 -> 2^24 and 2^24+1 is provably unrepresentable (not IsExactFloatNat 24 (2^24+1))."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_6_fp64_2pow53_plus1_unrepresentable
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "FP64 rounds 2^53+1 -> 2^53, fails IsExactFloatNat 53, and admits no IEEE-754 binary64 (E,F) encoding."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_7_hmma_k1166_accumulator_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Step-by-step hmmaDotFP32 at K=1166 on [-120,120] inputs drifts (16790160 != 16790161 = exactDot)."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "K=1024 uncancelled 53-bit product exceeds M_16/2 and wraps modulo M_16 while M_17 recovers it exactly."
    - id: OMRnsFp64LiveGB10Law.neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Naive sequential FP64 RNE gives 0 on 2^53 + 1 - 2^53, while 17-prime BF16-HMMA + CRT recovers exact 1."
    - id: QLdpc2DThresholdLaw.neg_ctrl_1_non_commuting_blocks_break_css
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Non-commuting 2x2 F_2 blocks MA*MB != MB*MA break H_X H_Z^T = 0 and yield an explicit anti-commuting Pauli pair."
    - id: QLdpc2DThresholdLaw.neg_ctrl_2_single_check_corruption_anticommutes
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Flipping 1 bit (col=0) in Z-check row 0 of BB(15x6) creates an anti-commuting pair with X-check row 54."
    - id: QLdpc2DThresholdLaw.neg_ctrl_3_single_pauli_error_triggers_syndrome
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Injecting a 1-qubit Pauli Z error at qubit 0 into wit_15x6 violates InKer H_X (triggers X-check row 54)."
    - id: QLdpc2DThresholdLaw.neg_ctrl_4_stabilizer_row_is_trivial_not_logical
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Row 0 of H_Z lies in ker(H_X) yet lies in rowSpace(H_Z), refuting ker(H_X) alone as a non-trivial logical test."
    - id: QLdpc2DThresholdLaw.neg_ctrl_5_inflated_k10_refuted_for_bb15x6
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Proves no k=10 CSS logical basis can exist for BB(15x6) because rank(H_X)=rank(H_Z)=86 forces k=8."
    - id: QLdpc2DThresholdLaw.neg_ctrl_6_weight7_violates_thickness2_deg3
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Universal pigeonhole proof: every 2-layer partition f : Fin 7 -> Bool forces degree >= 4 in at least one layer."
    - id: QLdpc2DThresholdLaw.neg_ctrl_7_non_abelian_d3_fails_4cycle
      refuted: true
      status: REFUTED_AS_EXPECTED
      summary: "Non-abelian dihedral group D_3 satisfies r*s != s*r and breaks circular-ladder 4-cycle closure."
---

# Lean 4 Formal Proof Verification Receipt (Paper #493+ Pre-Packaging, Rev 2)

## Scope & Honest Status
- **Status:** `VERIFIED` (formal mathematical models proved across MacBook Lean 4.32.2, MacBook Lean 4.36.0, and DGX Spark Lean 4.36.0 with `sorry_count: 0`, `native_decide_count: 0`, zero warnings, standard core axioms only).
- **Hardware & Simulation Boundary (`NOT_RUN` here):** These `.lean` files prove the mathematical models only; they do **not** qualify live GB10 hardware execution or Stim BP+OSD threshold runs. Live GB10 FP64 GEMM receipts (`gb10-fp64-fmm`) and live Stim BP+OSD Monte Carlo receipts (`qldpc-stim-bench`) are **not** yet bound and will be attached only after independent `@verifier` sign-off.

## Module 1: `proofs/OMRnsFp64LiveGB10Law.lean`
- **SHA-256:** `04eb7e84b31e96450e81a23e14b27cc025ba2360f1c9c2ed4c46da7d078bd089` (`1,475` lines, `72` theorems, `35` printed `#print axioms` checks, `10` broken-model negative controls).
- **Model-to-System Link:** Prime bank `[241, 229, 223, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73]` and Eisenstein roots `w^2 + w + 1 = 0 (mod p)` copied verbatim from `src/omsci_omega_rns_fp64_on_bf16_hmma_lean4.om` (lines 283–373).
- **Core Non-Vacuous Theorems Proved:**
  1. **IEEE-754 Exact Grids, 128-Bit RNE Non-Saturation & Bit-Level Binary64 Encoding:** `isExactFloatNat_of_le_pow`, universal impossibility `not_isExactFloatNat_pow_succ` (`¬ IsExactFloatNat sig (2^sig + 1)`), `bf16_int_exact_256`, `fp32_int_exact_2pow24`, `fp64_int_exact_2pow53`, full 128-bit `msbNat128` non-saturation `msbNat128_exact_u128` (`1 <= n < 2^128 -> 2^h <= n < 2^(h+1)` covering `(-M_17/2, M_17/2)`), explicit >64-bit RNE rounding witnesses `roundToFP64Nat_u128_rne_witnesses` (`roundToFP64Nat (2^100 + 2^30) = 2^100`, tie-to-even at `2^100 + 2^47`, sticky round-up at `2^100 + 2^47 + 1`), and constructive binary64 `(E, F)` normal encoding `ieee754_binary64_exact_encoding` (`1 <= n <= 2^53 -> (2^52 + F) * 2^(E - 1023) = n * 2^52`).
  2. **Step-by-Step Hardware `HMMA.16816.F32.BF16` Exactness:** `hmmaDotFP32_eq_exactDot` (rounding every BF16 operand, every FP32 product, and every FP32 running accumulator step up to `K <= 1165`), derived residue homomorphism `hmmaDotFP32_centered_mod_eq` (zero assumed hardware oracle), and arbitrary-`K` multi-tile modular accumulation `hmmaTiledMod_eq_exactDot_mod`.
  3. **16/17-Prime Eisenstein Bank Certification:** Semantic primality `fp64_17p_all_prime`, proved `pairwiseCoprime` (`fp64_16p_pairwiseCoprime`, `fp64_17p_pairwiseCoprime` via `checkPairwiseCoprime_sound`), exact 128-bit products (`M_16 > 2^116`, `M_17 > 2^122`, both `< 2^128`), Eisenstein splitting `fp64_17p_eisenstein_splitting`, and uncancelled 53-bit GEMM capacities (`K <= 652` for 16p; `K <= 47,663` for 17p).
  4. **Constructive Bezout / Garner CRT & End-to-End 0-ULP Theorems:** `xgcd_bezout`, `modInv_spec`, `crt_signed_unique`, `crtSigned_recover_exact`, flagship single-tile `om_rns_fp64_on_bf16_hmma_0ulp_end_to_end` (`K <= 1165`), and multi-tile `om_rns_fp64_tiled_hmma_0ulp_end_to_end` (`K <= 47,663`).
- **Exact Per-Toolchain Compilation & `#print axioms` Counts (35 printed declarations):**
  | Toolchain | Exit | Warnings / `sorry` / `native_decide` | `[]` | `[propext]` | `[propext, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` |
  |---|---:|---|---:|---:|---:|---:|
  | MacBook Lean `4.32.2` | `0` | `0 / 0 / 0` | `5` | `1` | `15` | `14` |
  | MacBook Lean `4.36.0` | `0` | `0 / 0 / 0` | `5` | `1` | `11` | `18` |
  | DGX Spark Lean `4.36.0` | `0` | `0 / 0 / 0` | `5` | `1` | `11` | `18` |

## Module 2: `proofs/QLdpc2DThresholdLaw.lean`
- **SHA-256:** `de4242f3496cafb5a56aaddda4af5a72255bcbb9322c6c42a199c40f3bf15060` (`3,397` lines, `97` theorems, `27` printed `#print axioms` checks, `7` broken-model negative controls).
- **Model-to-System Link:**
  - Concrete shift tuples and logical witness index lists for the 3 novel codes (`BB(15x6) [[180,8,16]]`, `BB(18x6) [[216,12,12]]`, `BB(12x9) [[216,8,14]]`) match `proofs/PfrQldpcHw.lean` (lines 209–234) verbatim.
  - Matrix-construction semantics (`H_X = [A | B]`, `H_Z = [B^T | A^T]` over `Z_ell x Z_m`) match `src/omsci_pfr_qldpc_hw.om` (lines 207–253, which hardcodes the 5 Bravyi benchmark codes and discovers novel codes via `hunt_bb_grid`); catalog summary parameters (`n, k, d_wit`, Thickness-2 biplanar, depth-7 AOD) match `paper/pfr_qldpc_hw.tex` Table 1.
- **Core Non-Vacuous Theorems Proved:**
  1. **Pauli Symplectic CSS Soundness (IFF):** `css_stabilizer_commutativity_iff` proves `(H_X H_Z^T = 0 mod 2) <-> (∀ i j, pauliCommute (xStab (H_X i)) (zStab (H_Z j)))` plus `css_rowSpace_hz_subset_ker_hx` (`rowsp(H_Z) ⊆ ker(H_X)`).
  2. **Bivariate Polynomial Ring `F_2[x,y]/(x^l - 1, y^m - 1)` Commutativity:** `polyMul_comm`, homomorphism `circMat_mul`, `circMat_comm`, `two_block_css_iff_commute` (`MA*MB = MB*MA <-> H_X H_Z^T = 0`), universal `bb_polynomial_ring_css_sound`, and exact BB symmetry `bb_hz_rowBasis_of_hx_rowBasis` (`H_Z = P_rev * H_X * Q_swap`, proving `rank(H_Z) = rank(H_X)` universally).
  3. **Exact F_2 Logical-Qubit Dimension Law & Constructive Inhabitation:** Constructive finite-vector-space Pigeonhole Principle (`vecF2_inj_le`, `vecF2_inj_imp_surj`, `vecF2_surj_le` with `[propext, Quot.sound]`, zero `Classical.choice`), universal lower bound `css_logical_dimension_lower_bound` (`k >= n - rank(H_X) - rank(H_Z)`), exact dimension equality `css_logical_dimension_exact` (`k = n - rank(H_X) - rank(H_Z)`), and constructive basis inhabitation `css_logical_basis_of_symplectic_dual` (`H_X L_Z^T = 0 ∧ H_Z L_X^T = 0 ∧ L_Z L_X^T = I_k -> IsCssLogicalBasis HX HZ k L_Z`).
  4. **Concrete Machine-Checked Theorems (with Explicit `IsCssLogicalBasis` Inhabitation!) for All 3 Novel Flagship Codes:**
     - `code_bb15x6_180_8_16_verified`: `n = 180`, ALL `90x90` pairs commute, `rank(H_X) = rank(H_Z) = 86`, **constructive inhabitation `∃ L : MatF2 8 180, IsCssLogicalBasis HX HZ 8 L`**, exact uniqueness `k = 8`, weight-6 checks, and certified non-trivial logical Z-operator `wit_15x6` (`wt = 16`, `InKer H_X` AND `¬ InRowSpace H_Z`, certifying `d <= 16`).
     - `code_bb18x6_216_12_12_verified`: `n = 216`, ALL `108x108` pairs commute, `rank(H_X) = rank(H_Z) = 102`, **constructive inhabitation `∃ L : MatF2 12 216, IsCssLogicalBasis HX HZ 12 L`**, exact uniqueness `k = 12`, weight-6 checks, and certified non-trivial logical Z-operator `wit_18x6` (`wt = 12`, `InKer H_X` AND `¬ InRowSpace H_Z`, certifying `d <= 12`).
     - `code_bb12x9_216_8_14_verified`: `n = 216`, ALL `108x108` pairs commute, `rank(H_X) = rank(H_Z) = 104`, **constructive inhabitation `∃ L : MatF2 8 216, IsCssLogicalBasis HX HZ 8 L`**, exact uniqueness `k = 8`, weight-6 checks, and certified non-trivial logical Z-operator `wit_12x9` (`wt = 14`, `InKer H_X` AND `¬ InRowSpace H_Z`, certifying `d <= 14`).
  5. **Hardware Topology Invariants:** `univ_thickness2_biplanar_deg3` and `univ_circular_ladder_4cycle_closure`.
- **Exact Per-Toolchain Compilation & `#print axioms` Counts (27 printed declarations):**
  | Toolchain | Exit | Warnings / `sorry` / `native_decide` | `[]` | `[propext]` | `[propext, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` |
  |---|---:|---|---:|---:|---:|---:|
  | MacBook Lean `4.32.2` | `0` | `0 / 0 / 0` | `1` | `1` | `11` | `14` |
  | MacBook Lean `4.36.0` | `0` | `0 / 0 / 0` | `1` | `1` | `11` | `14` |
  | DGX Spark Lean `4.36.0` | `0` | `0 / 0 / 0` | `1` | `1` | `11` | `14` |

## Broken-Model Negative Controls (`broken_model_controls: 17/17 refuted`)
All 17 deliberately broken models are formally refuted in Lean 4 (`refuted: true`, `REFUTED_AS_EXPECTED`, zero `sorry`, zero `native_decide`):
- `OMRnsFp64LiveGB10Law`: `neg_ctrl_1_15p_wraparound_witness`, `neg_ctrl_2_duplicate_prime_breaks_coprimality`, `neg_ctrl_3a_universal_single_residue_corruption`, `neg_ctrl_3b_17p_1bit_residue_corruption`, `neg_ctrl_4_bf16_257_loses_lsb`, `neg_ctrl_5_fp32_2pow24_plus1_loses_lsb`, `neg_ctrl_6_fp64_2pow53_plus1_unrepresentable`, `neg_ctrl_7_hmma_k1166_accumulator_drift`, `neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds`, `neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact` (`10/10` refuted).
- `QLdpc2DThresholdLaw`: `neg_ctrl_1_non_commuting_blocks_break_css`, `neg_ctrl_2_single_check_corruption_anticommutes`, `neg_ctrl_3_single_pauli_error_triggers_syndrome`, `neg_ctrl_4_stabilizer_row_is_trivial_not_logical`, `neg_ctrl_5_inflated_k10_refuted_for_bb15x6`, `neg_ctrl_6_weight7_violates_thickness2_deg3`, `neg_ctrl_7_non_abelian_d3_fails_4cycle` (`7/7` refuted).
