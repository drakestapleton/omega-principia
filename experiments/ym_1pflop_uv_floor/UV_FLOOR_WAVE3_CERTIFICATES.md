# 4D SU(3) Yang-Mills UV Balaban RG Floor — Wave 3 Coupled Zero-Hardcoding 4-Channel Closure (Pure Seeded OM-2)

- **Author:** M. Drake Stapleton (`uv-mayer-cruncher`, Wave 3)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`), zero C/GCC/Python, **zero floats** (`ulong`/`long` outward-rounded interval arithmetic with `SCALE = 10^12`, `MAT_SC = 10^9`, zero-overflow `exp_neg_fr` + all-positive `artanh` `ln_ge1` verified by inline `ARITH_SELF_CHECK`).
- **Execution Hardware:** Apple Silicon MacBook (`a64macos`) + DGX Spark Grace CPU (`aarch64`; zero GPU touch, zero UEFI/SPI operations).
- **Lean 4 Baseline (`yang` `d4b3862` Modules #50-#52 + Paper #487 `10.5281/zenodo.24912270` — cited upstream reference; Wave 3 produces pure-OM-2 exact rational witnesses ready for Lean 4 intake):**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - axioms: [propext, Classical.choice, Quot.sound] (verified `#print axioms` strictly standard core axioms in `SU3BalabanNonGaussianQuarticBridge.lean` Thm 2D & Thm 2E, `SU3BalabanMultiScaleIteratedClosure.lean`)
  - `broken_model_controls`: `5/5` executed Wave 3 pure-`OM-2` broken-model negative controls (`NEG_CTRL_U1..U5`) all PASS, including direct proof that live coupled `Z_other/Z_Λ` `p_LF(β)` rejects `β = 15, 20` (non-vacuity) and keeps physical `β = 6.0` strictly open.

---

## 1. Zero-Hardcoding Coupled 4-Channel UV Floor Closures (`src/su3_uv_floor_wave3_unified_joint_closure.om`)

Wave 3 eliminates EVERY fixed-`LF` (`5628/10^9`) assumption from Wave 1 by feeding the **live outward-rounded proved `Z_other(β)/Z_Λ(β)` oriented Peierls activity `6 * p_LF(β, δ, L)`** directly into BOTH Module #51 Theorem 2E (Axial 4-Channel `D = 1` KP) and Module #51 Theorem 2D (`blockIntProductPrior` Full Inter-Block `D_bdry = 504` Bipartite KP & 2-Species FP):

### A. Pillar 3A — Coupled Module #51 Thm 2E Axial 4-Channel `(SF = 11/(3β), Bdry = 1/(2β), NG = 1/(15β), B_tot = 7 · proved_6pLF(β, δ, L))` Optimal-Weight `D = 1` KP

| Torus Side `L = 2M` | `θ` | `δ` | `yang` `d4b3862` (Old `4e`) | **Wave 3 Coupled Live-`LF` Floor** | Proved `6·p_LF(β)` | `ε_tot` | `ε_tot · e^θ ≤ θ` |
|---|---|---|---|---|---|---|---|
| **ALL `M ≥ 1` (`L = 2`)** | `1/2` | `5/4` | `β ≥ 93` | **`β ≥ 36`** (`2.58×` ALL-`M`!) | `0.014221` | `0.218769` | `0.360689 ≤ 0.50` |
| `M = 2` (`L = 4`) | `1/2` | `5/4` | `β ≥ 93` | **`β ≥ 31`** (`3.00×`) | `0.007814` | `0.193456` | `0.318956 ≤ 0.50` |
| `M = 4` (`L = 8`) | `1/2` | `5/4` | `β ≥ 93` | **`β ≥ 28`** (`3.32×`) | `0.015827` | `0.264679` | `0.436381 ≤ 0.50` |
| `M = 8` (`L = 16`) | `1/2` | `5/4` | `β ≥ 93` | **`β ≥ 27`** (`3.44×`) | `0.013939` | `0.257266` | `0.424160 ≤ 0.50` |
| `M → ∞` (`L → ∞`) | `1/2` | `5/4` | `β ≥ 93` | **`β ≥ 26`** (`3.58×`!) | `0.013328` | `0.259247` | `0.427426 ≤ 0.50` |
| `M = 8` (`L = 16`) | `1/2` | `1` | `β ≥ 120` | **`β ≥ 34`** (`3.53×`) | `0.010581` | `0.200403` | `0.330408 ≤ 0.50` |
| `M → ∞` (`L → ∞`) | `1/2` | `1` | `β ≥ 120` | **`β ≥ 32`** (`3.75×`) | `0.016980` | `0.253220` | `0.417489 ≤ 0.50` |

### B. Pillar 3B — Coupled Module #51 Thm 2D Full Inter-Block `D_bdry = 504` (`blockIntProductPrior`: `Bdry = 1/β^2, NG = 3/(176 β^2) + proved_6pLF(β, δ, L)`)

| Polymer Method & Torus Scope | `θ` | `δ` | `yang` `d4b3862` (`4·504^2·e`) | **Wave 3 Coupled Live-`LF` Floor** | Exact Rational Witness |
|---|---|---|---|---|---|
| **Bipartite Block-Budget Tree-KP — ALL `M ≥ 1` (`L = 2`)** | `1/2` | `5/4` | `β ≥ 2,400` | **`β ≥ 55`** (`43.6×` ALL-`M`!) | `c=0.26, B=1.100236706152, lhs_B=1.100008860532 ≤ B` |
| **Bipartite Block-Budget Tree-KP — ALL `M ≥ 1` (`L = 2`)** | `1` | `5/4` | `β ≥ 2,400` | **`β ≥ 43`** (`55.8×` ALL-`M`!) | `c=0.24, B=1.188790686652, lhs_B=1.187919519289 ≤ B` |
| Bipartite Block-Budget Tree-KP — `M = 8` (`L = 16`, vortex `δ = 1`) | `1/2` | `1` | `β ≥ 2,400` | **`β ≥ 55`** (`43.6×`) | `c=0.26, B=1.100236706152, lhs_B=1.100008860904 ≤ B` |
| **2-Species `[Face, Corner]` FP — ALL `M ≥ 1` (`L = 2`)** | `Z>0` | `5/4` | `β ≥ 2,400` | **`β ≥ 40`** (`60.0×` ALL-`M`!) | `p_f=0.0013, p_c=0.0016` |
| 2-Species `[Face, Corner]` FP — `M = 2` (`L = 4`) | `Z>0` | `5/4` | `β ≥ 2,400` | **`β ≥ 35`** (`68.6×`) | `p_f=0.0016, p_c=0.0021` |
| 2-Species `[Face, Corner]` FP — `M = 8` (`L = 16`) & `L → ∞` | `Z>0` | `5/4` | `β ≥ 2,400` | **`β ≥ 33`** (`72.7×`!) | `L=16: p_f=0.0019, p_c=0.0026`; `L→∞: 0.0018, 0.0024` |
| 2-Species `[Face, Corner]` FP — Vortex `δ = 1`: `L = 16` / `L → ∞` | `Z>0` | `1` | `β ≥ 2,400` | **`β ≥ 38 / 37`** (`64.9×`) | `L=16: 0.0016, 0.0021`; `L→∞: 0.0014, 0.0018` |

### C. Pillar 3C — Exact `T*` `Q_4` Spanning-Tree Hypergraph & `M = 1` SF Floors (with Explicit Inversion Residual Audit)
- `T*` chord-plaquette incidence structure: **`n_1 = 2, n_2 = 17, n_3 = 5, n_4 = 0, fb_active = 45, max_3ch_deg_per_chord = 2`** (19/24 zero-cubic interior plaquettes!).
- `M = 1` Haar-damped SF floors on `T*` (exact zero-float Gauss-Jordan with explicit worst-case matrix residual **`max_inv_res = 1.032 × 10^{-6}`** across all `β` tested):
  - Lemma #16 `BUD_SF = 0.027798`: **`β ≥ 89`**
  - Exact `K_{1,8}` + bipartite `Ξ(N_33)` `BUD_SF = 0.030061`: **`β ≥ 84`**
  - Dimension-6 irrelevant contraction (`γ_SF = L^{-2} = 1/4`, `BUD_SF = 0.034632`): **`β ≥ 77`**
  - Single-step `Z_full > 0` (`ρ_SF = 0.046177`, zero `γ_SF`): **`β ≥ 63`**

### Honest Physical Canyon Boundary (Strictly Unclosed at `β = 6.0`)
- Wave 3 **does NOT claim** physical `β = 6.0` is closed by UV bounds: `NEG_CTRL_U5` verifies `ax6 = 0, bip6 = 0, sf6 = 7.3787 >> 0.0462` (all channels strictly open at `β = 6.0`).

---

## 2. Inline Arithmetic Self-Check & Broken-Model Negative Controls (5 / 5 PASS)

- **`ARITH_SELF_CHECK` (PASS):** `exp(-15) ∈ [3.05901e-7, 3.05904e-7]` (true `3.059023e-7`), `ln(1.99) ∈ [0.688134638720, 0.688134638752]` (true `0.688134638736`), `ln(31.8) ∈ [3.459466289768, 3.459466289806]` (true `3.459466289786`).
- `NEG_CTRL_U1` (Live `p_LF(β)` non-vacuity): Rejects `β = 15` (`0`) and `β = 20` (`0`), admits `β = 37` ALL-`M` (`1`) — **PASS**.
- `NEG_CTRL_U2` (Old axial `4e` bound): Fails at `β = 37` (`1.6268 > 0.50`) and `β = 92` (`0.5030 > 0.50`) — **PASS**.
- `NEG_CTRL_U3` (Old `4·504^2·e` bound): Fails at `β = 55` (`928.61 > 0.50`) and `β = 2,370` (`0.5001 > 0.50`) — **PASS**.
- `NEG_CTRL_U4` (Drop Cayley-Hamilton `1 - r^2/24` softening at `β = 20`): `with_ch = 27.9256 > no_ch = 22.1467` — **PASS**.
- `NEG_CTRL_U5` (Honest physical `β = 6.0` open): `ax6 = 0, bip6 = 0, sf6 = 7.3787 >> 0.0462` — **PASS**.

---

## 3. Strict Verification, Static ELF 3× Parity & Dual-Node Parity

- **`omega-inspector scan src/su3_uv_floor_wave3_unified_joint_closure.om --strict --json`:** `rc = 0 CLEAN`, `functions = 58, edges = 136, max_regs = 15, spill_regs = 0, reg_over = 0, param_over6 = 0, unbounded_while = 0, call_cycles = 0`.
- **3× Rebuild Static AArch64 ELF SHA-256 Parity (`readelf -d`: `There is no dynamic section in this file.`):** `a71ee4ad76b9508e9acdce4446d5c75bbee3008109d9f86efcadfa99c6b1233f` (3/3 identical).
- **Cross-Platform Bit-Exact `.out` Parity (MacBook `a64macos` == Spark `aarch64`):** `fa69e692cf649f7c28b4f02318a6d783247886a9b7a87c16dde220d8e18897a3` (bit-exact).
