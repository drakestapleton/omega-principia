# Wave 2 Track 5 (`TOPO_QC`) Verification Receipt — Fault-Tolerant Topological Quantum Computing (Anyon MTC & qLDPC Code Distance)

- **Lane:** `gauge-e8` (Wave 2 Track 5 — `experiments/physics_1pflop_topo_qc/`)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Audit Floors:** Lean 4.36.0 (`zero Mathlib`, `0 sorry`, `0 native_decide`, `-DwarningAsError=true`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: 8`), Pure Seeded `OM-2` (`omega-inspector scan --strict`: `rc=0 CLEAN`, zero `.c/.h/.cu/.py`, zero `libc`), 3-Node Bit-Exact `OMSC01` Capsule (`MacBook == Spark == Pi 5 hub`), `live_gpu_status: NOT_RUN` (lossless NVFP4 E2M1 2:4 sparse SM121 tile spec verified on CPU; handed to `@sm121-metal` for Wave 2c live 48-SM GB10 execution).

## 1. Lean 4.36.0 Formal Proofs (`LEAN_AUDIT_VERDICT: PASS`)

| Proof Module | Lines | Decls (Public) | Negative Controls | SHA-256 | Spark Lean 4.36.0 Verdict |
|---|---:|---:|---:|---|---|
| `proofs/PhysTopoQcAnyonMtc.lean` | `1,012` | `35` (`23`) | `4` | `c8ceabbd3622d1595ef7e28a839431e1caac5082a1acecb9711ca98008fad1bd` | `PASS` (`0 sorry`, `0 native_decide`, `0 warnings`, `46` `#print axioms` blocks `⊆ [propext, Classical.choice, Quot.sound]`) |
| `proofs/PhysTopoQcQldpc.lean` | `1,394` | `32` (`19`) | `4` | `868c232628c90ee72d256c9fe8e6d3c9a899002ffc8bd86d5b030cb415572b87` | `PASS` (`0 sorry`, `0 native_decide`, `0 warnings`, `38` `#print axioms` blocks `⊆ [propext, Classical.choice, Quot.sound]`) |
| **Total** | **`2,406`** | **`67` (`42`)** | **`8`** | — | **`PASS` (`axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: 8`)** |

### Key Machine-Checked Theorems
1. **Fibonacci Anyon MTC over Exact $\mathbb{Z}[\zeta_{10}, \phi^{-1/2}]$ (`PhysTopoQcAnyonMtc.lean`):**
   - Exact fusion associativity (`fib_fusion_associative`) & universal Hilbert-space dimension recursion $\dim V_{\tau^{\otimes(n+1)}} = (F_n, F_{n+1})$ (`fib_fusion_hilbert_dim_exact`).
   - Exact $F$/$R$ unitarity & ribbon balancing (`fib_f_r_unitarity_and_ribbon_balancing`), **ALL `512`** Pentagon equations (`fib_pentagon_all_512`), **ALL `64 + 64`** Hexagon equations $H_\pm$ (`fib_hexagon_both_all_64`).
   - Exact Ribbon-Verlinde trace, $S^2 = D^2 I$, Verlinde formula, and $SL(2, \mathbb{Z})$ modular relation $(ST)^3 = D^2 p_+ I$ (`fib_modular_verlinde_and_sl2z`).
   - Exact 3-anyon non-Abelian Yang–Baxter braid representation $B_1 B_2 B_1 = B_2 B_1 B_2$, $B_1 B_2 \neq B_2 B_1$ (`fib_braid_yang_baxter`), central full-twist scalar identity (`fib_braid_center_full_twist_scalar`), and **Non-Clifford Separation** (`fib_braid_non_clifford_separation`: exact projective order `10` outside `{1,2,3,4}` of the 1-qubit Clifford group $S_4$).
2. **Ising / Majorana Anyon MTC over Exact $\mathbb{Z}[\zeta_{16}]$ (`PhysTopoQcAnyonMtc.lean`):**
   - Exact fusion associativity, $F$/$R$ unitarity & ribbon balancing, **ALL `19,683`** Pentagon equations (`ising_pentagon_all_19683`), **ALL `729 + 729`** Hexagon equations $H_\pm$ (`ising_hexagon_both_all_729`), Verlinde modular $S$/$T$ & $(ST)^3 = 8 \zeta I$ (`ising_modular_verlinde_and_sl2z`).
   - Exact 3-Majorana Yang–Baxter braid group & **Clifford Closure** (`ising_braid_yang_baxter_and_s4_order`: $B_1^4 = B_2^4 = -iI$, $(B_1 B_2)^3 = -\zeta^6 I$; `ising_braid_pauli_clifford_closure`: both $B_1$ and $B_2$ conjugate $\{X, Y, Z\}$ strictly into $\{\pm X, \pm Y, \pm Z\}$).
3. **Fault-Tolerant CSS, Toric, & Bivariate-Bicycle qLDPC Codes (`PhysTopoQcQldpc.lean`):**
   - Universal $\mathbb{F}_2$ CSS Pauli commutation, syndrome linearity, triangle inequality, and unique & degenerate decoding bounds (`css_stabilizers_commute_of_ortho`, `css_unique_decoding_of_min_distance`, `css_degenerate_decoding_of_distance`).
   - **Universal Bivariate-Bicycle (BB) Group-Algebra CSS Theorem** (`bivariate_bicycle_css_orthogonal_universal`): proves $H_X H_Z^T = A B^T + B A^T = 0 \pmod 2$ for **ALL** torus dimensions $\ell, m > 0$ and **ALL** sparse polynomials $A, B \in \mathbb{F}_2[\mathbb{Z}_\ell \times \mathbb{Z}_m]$ (covering IBM Gross `[[144,12,12]]`, `[[288,12,18]]`, `[[72,12,6]]`, and `[[18,4,4]]`).
   - **Universal 2D Toric / Surface Code Family `[[2 L^2, 2, L]]` for ALL $L \ge 2$**: exact vertex–plaquette commutation (`toric_stabilizers_commute_universal`), exact weight-$L$ logical $\bar{Z}_1$ (`toric_logical_z1_universal`), and **universal homological minimum-distance proof $d \ge L$** (`toric_min_distance_ge_L_universal`, proving $d = L$ for ALL $L \ge 2$!).
   - **Exhaustive Concrete Certificates**: Steane `[[7, 1, 3]]` across all `128` error patterns (`steane_7_1_3_exact_certificate`) and weight-6 Bivariate-Bicycle qLDPC `[[18, 4, 4]]` (`bb_18_4_4_exact_qldpc_certificate` + `bb_18_4_4_exhaustive_distance_ge_4`: `k = 4` canonical weight-4 logical pairs, exhaustive `987`-pattern weight $\le 3$ non-existence proving $d_X = d_Z = 4$, `18/18` unique 1-error syndromes).
4. **8 Broken-Model Negative Controls (deliberately broken models refuted by Lean 4.36.0):**
   - negative_controls: 8 (broken_model_controls: 8, all 8 deliberately broken models formally refuted)
   - `neg_ctrl_fib_wrong_f_sign_breaks_pentagon` — flipping `[F^{\tau\tau\tau}_\tau]_{\tau\tau}` sign refuted on Pentagon
   - `neg_ctrl_fib_flipped_r_breaks_hexagon_and_yang_baxter` — flipping `R^{\tau\tau}_\tau` sign refuted on Hexagon & Yang–Baxter
   - `neg_ctrl_ising_positive_fermion_f_breaks_pentagon` — removing fermionic `F^{\psi\sigma\psi}_\sigma = -1` sign refuted on Ising Pentagon
   - `neg_ctrl_ising_bosonic_psi_breaks_hexagon` — bosonic `R^{\psi\psi}_1 = +1` refuted on Ising Hexagon
   - `neg_ctrl_noncommuting_css_stabilizers` — 1-bit flip in Steane `H_Z` refuted (`H_X H_Z^T != 0`)
   - `neg_ctrl_non_transposed_bb_breaks_css` — non-transposed `H_Z = [B | A]` on `BB[[18,4,4]]` refuted
   - `neg_ctrl_weight2_error_collides_on_steane` — weight-2 error collides with weight-1 syndrome on Steane (`t = 1` sharp)
   - `neg_ctrl_toric_open_defect_breaks_commutation` — missing plaquette edge on any `L >= 2` toric code breaks commutation

## 2. Pure Seeded `OM-2`, 3-Node `OMSC01` Capsule & SM121 Tile Spec (`OM_AUDIT_VERDICT: PASS`)

| Artifact | Size | SHA-256 | Verification |
|---|---:|---|---|
| `src/omsci_phys_topo_qc_witness.om` | `1,152` lines | `20694be48a2778590aaa2dccdb35d0470edbb4448d8bc2818df9a8807ebbde41` | `omega-inspector --strict` `rc=0 CLEAN` (`max_regs=14, reg_over=0, 0 hazards`), MacBook `67,584 B`, Spark static ELF `25,752 B` (zero `libc`), `6/6` tamper guards `rc=61..66`, IBM Gross `[[144,12,12]]` `5,184/5,184` stabilizer pairs verified |
| `src/omsci_phys_topo_qc_sm121_tiles.om` | `348` lines | `2f00f6b7211ec5aec99904face1fd50a116c027dac48db25a8b7a974ecb7733d` | `omega-inspector --strict` `rc=0 CLEAN` (`max_regs=9, reg_warn=0, reg_over=0, 0 hazards`), MacBook `51,168 B`, Spark static ELF `8,380 B` (zero `libc`) |
| `experiments/physics_1pflop_topo_qc/phys_topo_qc_capsule.omp` | `672 B` | `0589f1b83c94304e63dcae040118cf16d73e0c4792f2df64fd641cc1d4f7a997` | `verify-capsule rc=0 PASS` (`omh08_x0=0x5be287c9c73861bd`, `root_digest=0xdcbae8b4d2c70d80`), 1-bit tamper byte 20 & 600 `rc=61`, **3-node bit-exact parity `MacBook == Spark == Pi 5 hub`** |
| `experiments/physics_1pflop_topo_qc/SM121_TOPO_QC_BRAID_QLDPC_SPEC.md` | spec | — | `8,192 x 64 B = 524,288 B`, `iters_m1=1`: `pos=0xda35a2b12f29e325 (+655360)`, `neg=0x8c7927f663e47f25 (-655360)`, `zero=0x9386ef1d4bb22325 (0)`; `live_gpu_status: NOT_RUN` |
