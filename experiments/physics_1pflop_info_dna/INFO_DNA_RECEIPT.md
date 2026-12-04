# Information Theory, $\mathbb{F}_4$ DNA Channel Coding, Gibbs–Pinsker/DPI & Landauer Thermodynamics Receipt (Wave 4 Track W4-4)

- **Lane:** `adhm-pde` (Wave 4 Track W4-4: Universal $q$-ary / $\mathbb{F}_4$ DNA Channel Coding Bounds, Certified 50%-GC Homopolymer-Free DNA Codebook, Universal Gibbs–Pinsker & Coarse-Graining DPI, and Landauer Bit-Erasure Floor vs Reversible Toffoli/Fredkin Logic)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `51` theorem/lemma declarations (`69/69` axiom checks) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems and broken-model controls listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` native CPU binaries across 3 independent nodes (`MacBook == Spark == Pi 5 hub`). Live 48-SM Blackwell silicon execution of the Wave 4 $\mathbb{F}_4$ DNA-Syndrome workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 4 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified: `iters_m1=1` `pos=0x6331d7d1a13a2325 (+196608)`, `neg=0x77ae6bf1bf202325 (-196608)`, `zero=0x9386ef1d4bb22325 (0)`).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysInfoChannelDna.lean` | Lean 4.36.0 Universal Singleton/Hamming/Plotkin Bounds, Certified 16x6 GC-50% Homopolymer-Free $d_{\min}=4$ DNA Codebook, Universal Gibbs–Pinsker & Coarse-Graining DPI, Landauer 300 K Floor & Reversible Toffoli/Fredkin Proofs (`51` decls, `6` `neg_ctrl_*`) | `1,500` lines | `66ba8bbd3a1e9b1e521364255a255e2bb8cb15937180f412731828939f727cc0` |
| `src/omsci_phys_info_dna_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Proof Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, `0` hazards, MacBook Mach-O `67,584 B`, Spark static ELF `19,376 B`) | `690` lines | `99e8eab04a10b89b8451cf97b33e9af4c960c7a8b93aa41412b19964cc9a85fa` |
| `src/omsci_phys_info_dna_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse $\mathbb{F}_4$ DNA-Syndrome SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, `0` hazards, MacBook Mach-O `51,168 B`, Spark static ELF `8,584 B`) | `289` lines | `50761519193b3f0e6ce75abe7c2132afe319f60a64f287553b51e86834c81d87` |
| `experiments/physics_1pflop_info_dna/phys_info_dna_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x62ac4a2e2b9a43f3`, `root_digest=0x68cd2f69853a10ad`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `6d9da53a5e7a42092cd5d0e264b6b6c43677913802f1b609aaa3b03291e1e026` |
| `experiments/physics_1pflop_info_dna/SM121_INFO_DNA_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 4 $\mathbb{F}_4$ DNA-Syndrome tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Information Theory, DNA Coding & Landauer Theorems (`51` Decls, `6` Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysInfoChannelDna.lean`):**
  1. `neg_ctrl_1_singleton_exceeded_forces_collision` (exceeding the DNA Singleton bound `M=17 > 4^2=16` at `n=4, d=3` is impossible)
  2. `neg_ctrl_2_hamming_sphere_packing_exceeded` (exceeding the DNA Hamming sphere-packing bound `7 * 10 = 70 > 64` at `n=3, d=3` is impossible)
  3. `neg_ctrl_3_plotkin_bound_exceeded_dna` (exceeding the DNA Plotkin bound `5 * (16 - 12) = 20 > 16` at `n=4, d=4` is impossible)
  4. `neg_ctrl_4_distinct_distributions_positive_kl_pinsker` (distinct distributions `P=(3/4,1/4) != Q=(1/2,1/2)` have strictly positive divergence strictly exceeding Pinsker `144 > 140`)
  5. `neg_ctrl_5_irreversible_and_gate_forces_landauer_compression` (2-input classical irreversible AND merges 3 states -> `fiber(0)=3`, `phaseCompressionProd=27 >= 4`)
  6. `neg_ctrl_6_sub_landauer_erasure_violates_second_law` (claiming 1-bit irreversible erasure at `300 K` for `2.0e-21 J` strictly violates the Landauer floor `> 2.8707e-21 J`)

- **Headline Proved Universal Theorems:**
  1. **Universal $q$-ary Singleton, Hamming ($d \ge 3$), and Plotkin Bounds + Certified DNA Codebook (`singleton_bound_qary_universal`, `hamming_sphere_packing_d3_universal`, `plotkin_bound_qary_universal`, `dna_gc50_homopolymer_free_d4_code_certified`):**
     - Proved from pure zero-Mathlib finite Pigeonhole (`card_le_of_injective_fin`), disjoint radius-1 ball injection, and Cauchy–Schwarz SOS variance double-counting, specialized to DNA ($q=4$), plus an explicit `16`-codeword (`4` bits/hexamer) $50\%$-GC, zero-homopolymer (`run <= 1`), $d_{\min}=4$ DNA error-correcting codebook (`120/120` pairs verified).
  2. **Exact Csiszár–Kullback–Topsøe SOS Kernel, Universal Gibbs–Pinsker Bound & Coarse-Graining DPI (`kl_pinsker_second_deriv_sos_kernel`, `gibbs_and_pinsker_universal`, `chi_square_dominance_and_coarse_graining_dpi`):**
     - Proves $(p+2q)^3 - 27pq^2 = (p-q)^2(p+8q) \ge 0$, universal $m$-term Titu SOS induction (`titu_universal_m`), Gibbs non-negativity & strict equality iff $P=Q$, sharp universal Pinsker $2S D_{\mathrm{TP}}(P\|Q) \ge \|P-Q\|_1^2$, Pearson $\chi^2 \ge D_{\mathrm{TP}}$, and exact coarse-graining DPI residual $9(p_1q_2-p_2q_1)^2 \ge 0$.
  3. **Sharp Hyperbolic $\ln 2$ Bracket, 300 K Landauer Floor & Reversible Toffoli/Fredkin Control (`ln2_rational_bracket_and_landauer_300K`, `landauer_reversible_involution_zero_compression`, `landauer_irreversible_merge_forces_compression`, `toffoli_fredkin_reversible_zero_erasure`):**
     - Brackets $\ln 2 \in (0.6931, 0.6932)$ and $k_B(300\,\mathrm{K})\ln 2 \in (2.8707, 2.8712)\times 10^{-21}\,\mathrm{J/bit}$, proves exact finite-state compression dichotomy ($\prod m_y^{m_y}=1$ for involutions vs $\ge 4$ for merges), and certifies 3-bit Toffoli & Fredkin involution/zero-erasure/Hamming-weight-conservation/NAND-universality.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_info_dna`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_info_dna_witness.om --strict --json`: `rc=0 CLEAN` (`functions=45, edges=69, max_regs=11, reg_warn=0, reg_over=0, 0 hazards`).
- `omega-inspector scan src/omsci_phys_info_dna_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`functions=17, edges=24, max_regs=12, reg_over=0, eager_bounds=0, 0 hazards`).
- `omega-inspector verify-capsule experiments/physics_1pflop_info_dna/phys_info_dna_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x62ac4a2e2b9a43f3`, `root_digest=0x68cd2f69853a10ad`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`.
- 3-node bit-exact `.omp` SHA-256 parity (`MacBook == Spark == Pi 5 hub`): `6d9da53a5e7a42092cd5d0e264b6b6c43677913802f1b609aaa3b03291e1e026` (`OM_AUDIT_VERDICT: PASS`).
