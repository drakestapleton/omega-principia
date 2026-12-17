# Pre-Registration: E5 4D SU(3) Tile SM121 5-Op SD RG Tomography & Grid-4 (30^4, beta=6.4315) Blind Mass-Gap Scaling on GB10

- **Date (UTC):** 2026-12-17
- **Author:** Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
- **Repository:** `omega-principia` (worktree branch `ym-wave-20261217`) + `omega-mv` (`c7193dd82`)
- **Hardware:** NVIDIA DGX Spark GB10 (48-SM Blackwell SM121, 128 GiB LPDDR5X unified memory) via 100% Pure Seeded OM-2 userspace Linux `vfio-pci` + ARM SMMUv3 (`omega-vfio-compute-48g-v6 --hold`), zero CUDA, zero `nvidia.ko`, zero C/Python.

## Part 5A: Pure-Omega Tile Compiler SM121 Kernel (`su3_sd5_score`)
- **Pinned `omega-mv` commit:** `c7193dd82daeaee214d926ff8a04b7d47d3ee71f`
- **Op:** `TI_OP_SU3_SD5_SCORE` (`op = 21`) in `gpu/tile/{ir.om,emit_sm121.om,gate.om}`
- **Verified SASS:** `345` SM121 instructions (`5,632` B), `max_reg = 43`, `peak_regs = 50 <= 62`, `spills = 0`, `smem = 0`, `nvdisasm -b SM121` `0 INVALID`, Mac == Spark bit-exact SHA-256 `1a2c8f63bdf62625cd39107a35ded3aad96e24675cdd7463d325ead023a5ad3a`.
- **Live Silicon Parity Gate:** Dispatch `su3_sd5_score` directly on GB10 SM121 over `vfio-pci` on synthetic + live-thermalized 5-operator $\mathfrak{su}(3)$ score batches; assert `max_abs_diff < 1e-5` vs exact host FP64 reference and assert both `mutMode=1` (compute mutant) and `mutMode=2` (stall mutant) are killed cleanly.

## Part 5B-1: Live 48-SM GB10 5-Operator SU(3) Schwinger-Dyson RG Tomography (`16^4 -> 8^4 -> 4^4`)
- **Operator basis (5 gauge-invariant operators):**
  1. $O_1$: $1 \times 1$ planar plaquette (Wilson fundamental)
  2. $O_2$: $1 \times 2$ planar rectangle (Symanzik LW)
  3. $O_3$: $2 \times 2$ planar square loop
  4. $O_4$: 6-link non-planar chair loop
  5. $O_5$: 6-link non-planar twisted/bent loop
- **Bare couplings:** $\beta \in \{12.0, 9.0, 6.0, 3.0, 1.45\}$ on $16^4$ ($65,536$ sites, $18.87$ MiB link payload), thermalized live on 48-SM GB10 (`nTherm=40`, `nOr=4`, `8` independent measurements per $\beta$ separated by `nSep=4` HB+4OR sweeps).
- **Exact $2^4$ block-spin decimation:** $16^4$ ($k=0$) $\to 8^4$ ($k=1$) $\to 4^4$ ($k=2$) using gauge-covariant staple-weighted block links projected to $SU(3)$.
- **Pre-registered Controls & Measurements:**
  - **Self-recovery control ($k=0$ bare Wilson):** On unblocked $16^4$ configs, the 5-op SD regression MUST recover $\hat{\beta}_1 \approx \beta$ within `2.5%` relative error and $|\hat{\beta}_{2..5}| / \hat{\beta}_1 < 0.05$ across $\beta \in \{12, 9, 6, 3, 1.45\}$.
  - **Blocked effective couplings ($k=1, k=2$):** Record exact 5-vector $(\hat{\beta}_1^{(k)}, \dots, \hat{\beta}_5^{(k)})$, Symanzik ratio $c_1/c_0 = \hat{\beta}_2^{(k)} / \hat{\beta}_1^{(k)}$, and SD residual norm for downstream `E7` 2-step RG contraction certification.

## Part 5B-2: Live 48-SM GB10 Grid-4 ($30^4, \beta_4 = 6.4315$) Blind Mass-Gap Continuum Scaling
- **Exact Necco-Sommer (2002) Eq. 2.6 matching** (identical to Grid 1..3 `DERIVATION.md`):
  - Grid 1: $L_1=12, \beta_1=5.8500, r_0/a_1=4.0609, R \in \{2,4\}, n_{\mathrm{APE}} \in \{4,8,12,16\}, t_1=2$
  - Grid 2: $L_2=18, \beta_2=6.0999, r_0/a_2=6.0909, R \in \{3,6\}, n_{\mathrm{APE}} \in \{9,18,27,36\}, t_1=3$
  - Grid 3: $L_3=24, \beta_3=6.2662, r_0/a_3=8.1213, R \in \{4,8\}, n_{\mathrm{APE}} \in \{16,32,48,64\}, t_1=4$
  - **Grid 4 (NEW):** $L_4=30, \beta_4=6.4315, r_0/a_4=10.1520, R \in \{5,10\}, n_{\mathrm{APE}} \in \{25,50,75,100\}, t_1=5$
  - Scale ratios: $a_1 : a_2 : a_3 : a_4 = 30 : 20 : 15 : 12$, $(a_k/r_0)^2 \propto 900 : 400 : 225 : 144$, physical box $L_k a_k = 2.955\,r_0$, link payload `30^4 * 4 * 72 = 233,280,000` bytes (`222.47 MiB`).
- **Pre-registered Chain Schedule & Seeds (STRICTLY LOCKED BEFORE FIRST RUN):**
  - 8 independent chains on $30^4$, $\beta_4 = 6.4315$, `nTherm = 60`, `nMeas = 25`, `nSep = 4`, `nOr = 4` (`200` total $30^4$ configurations, `100` discovery + `100` blind holdout):
    - **Discovery split (4 chains, 100 configs):**
      - `D0`: `init=COLD (0)`, `seed=6431501`
      - `D1`: `init=HOT  (1)`, `seed=6431502`
      - `D2`: `init=COLD (0)`, `seed=6431503`
      - `D3`: `init=HOT  (1)`, `seed=6431504`
    - **Blind Holdout split (4 chains, 100 configs — NEVER touched for GEVP eigenvector / basis selection):**
      - `H0`: `init=COLD (0)`, `seed=6431505`
      - `H1`: `init=HOT  (1)`, `seed=6431506`
      - `H2`: `init=COLD (0)`, `seed=6431507`
      - `H3`: `init=HOT  (1)`, `seed=6431508`
- **Pre-registered Gates & Falsification Criteria:**
  1. **Hardware & Telemetry Gate:** `GPU_SELFTEST_PASS`, `PID_PRE == PID_POST`, `test-vec-vfio` `rc=0` before & after, `XID_DELTA = 0`, `payload_bytes = 233,280,000` (`FULL_WORKLOAD_GPU_PASS`).
  2. **Hot-vs-Cold Thermalization Convergence Gate:** Mean plaquette difference $|\langle P \rangle_{\mathrm{HOT}} - \langle P \rangle_{\mathrm{COLD}}| < 0.001$ on both discovery and holdout splits.
  3. **Strict Blind Holdout GEVP Gate:** Fit $8 \times 8$ GEVP eigenvectors at $(t_0=0, t_1=5)$ ONLY on `D0..D3`; project `H0..H3` without refitting; require positive, monotonic, reflection-positive principal correlator $C_{\mathrm{eff}}(t)$ on $t \in \{0, 5, 10\}$ and positive mass gap $m_0 r_0 > 2.5$ (consistent with continuum glueball $0^{++}$ $m_{0^{++}} r_0 \approx 3.9 \text{--} 4.2$ in $2.955\,r_0$ box).
  4. **Zero-Shot Cross-Scale & 4-Point $O(a^2)$ Continuum Gate:** Project Grid-4 holdout using zero-shot eigenvectors transferred from Grid 1 (`G1 -> G4`) and Grid 3 (`G3 -> G4`), compute the 4-point $O(a^2)$ continuum extrapolation across $L \in \{12, 18, 24, 30\}$, and score MDL held-out Turing gain via `turing_score.om` against the null non-decaying/random-projection baseline.
  5. **Honest Scope Boundary:** This is a live 48-SM Monte Carlo continuum-scaling and RG-tomography experiment; it does NOT claim an analytic proof of the Clay $a \to 0$ mass gap (`clay_solved=0, as_to_0_open=1`).
