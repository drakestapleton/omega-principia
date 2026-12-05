---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "yang_mills_su3_gb10_sm121_track4"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 39124992
    gemm_shape: "3072x3072x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 userspace VFIO v5 (/tmp/omega_vfio_kern.shm, PID 137194 untouched, SLICE_UNCACHED=0x780000000)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 1607
    dmesg_after: 1607
    fault: "0x00000000"
    total_launches: 12
    max_payload_bytes: 39124992
    gemm_shapes:
      - "1536x1536x112"
      - "3072x3072x112"
  lean4:
    files:
      - "proofs/YangMillsSu3Gb10Sm121ScalingLaw.lean"
    theorems_checked: 19
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Classical.choice"
      - "Quot.sound"
    negative_control: "refuted (10/10 broken-model controls refuted in standalone Lean 4.36.0 on Spark and MacBook Lean)"
    broken_model_controls:
      - name: "neg_ctrl_01_ozaki_missing_cross_term"
        refuted: true
      - name: "neg_ctrl_02_nonunitary_trace_violates_bound"
        refuted: true
      - name: "neg_ctrl_03_cached_slice_below_30gib"
        refuted: true
      - name: "neg_ctrl_04_vram_overlap_collision"
        refuted: true
      - name: "neg_ctrl_05_microkernel_512b_fails_full_workload"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_fails_fp32_parity_gate"
        refuted: true
      - name: "neg_ctrl_07_anti_contraction_rg_fails"
        refuted: true
      - name: "neg_ctrl_08_nonlocal_blowup_fails_ceiling"
        refuted: true
      - name: "neg_ctrl_09_anti_peierls_tail_fails"
        refuted: true
      - name: "neg_ctrl_10_zero_gap_scaling_fails"
        refuted: true
---

# Track 4 Audit Receipt — Full 48-SM Blackwell GB10 (SM121) 4D `SU(3)` Zero-CUDA Engine

- **Date:** 2026-12-05
- **Scope:** `FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=39124992` `gemm_shape=3072x3072x112` (`XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=137194 == PID_POST=137194`, `DMESG_BASE=1607 == DMESG_AFTER=1607`, `fault=0x00000000`, `SLICE_UNCACHED=0x0000000780000000`)
- **Implementation Purity:** 100% Pure Seeded `OM-2` (`/home/drakestapleton/canon/omega-mv/seed/out/omc`, static AArch64 ELF, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram).
- **Files Delivered in Branch Workspace:**
  - `src/su3_gb10_sm121_gpu_engine.om` — `omega-inspector scan --strict`: `CLEAN` (`rc=0`, `max_regs=12`, `reg_over=0`, `param_over6=0`)
  - `src/su3_gb10_rg_peierls.om` — `omega-inspector scan --strict`: `CLEAN` (`rc=0`, `max_regs=15`, `reg_over=0`, `param_over6=0`)
  - `src/su3_gb10_scaling_16.om` — `omega-inspector scan --strict`: `CLEAN` (`rc=0`, `max_regs=13`, `reg_over=0`, `param_over6=0`)
  - `proofs/YangMillsSu3Gb10Sm121ScalingLaw.lean` — `19/19` declarations verified (`9` positive + `10` `neg_ctrl_*`, `0 sorry`, `0 native_decide`)

---

## 1. Live 48-SM Blackwell GB10 (SM121) `FULL_WORKLOAD_GPU_PASS` Telemetry

All 12 live silicon launches executed on ALL 48 SMs (192 Tensor Cores, `HMMA.16816.F32.BF16`) via **3-limb Ozaki-BF16 FP32-exact splitting** (`6` cross-terms packed small-to-large into `K = 112` BF16 columns) over the VFIO v5 uncached top-2 GiB coherent slice (`0x780000000`), under strict `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` discipline with `PID 137194` (`omega-vfio-compute-32g-v5 48 --reflex`) completely untouched:

| Burst / Workload | Lattice & $\beta$ | Shape ($M \times N \times K$) | Payload Bytes | `gpu_us` | `max_diag_err_fp64` | `max_off_err_fp64` | Key Live GPU Observable | Scope & Fault |
|---|---|---|---:|---:|---:|---:|---|---|
| **Parity Gate (Ozaki-3)** | $4^4$, $\beta=6.00$ | `1536x1536x112` | `10,125,312` | `40,715` | **`0.0000001`** (`1e-7`) | **`0.0000001`** | `bf16_diffs=0`, `P3_cpu=P3_gpu=0.5995257` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **Neg-Ctrl (Raw 1-Limb BF16)** | $4^4$, $\beta=6.00$ | `1536x1536x32` | `9,633,792` | `30,645` | `0.0023095` (`23,095x` worse) | — | Proves 3-limb Ozaki essential for `<1e-6` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **L8 Snap Dry-Run (Plaq + SD)** | $8^4$, $\beta=6.00$ | `3072x3072x112` + `1536x1536x112` | `39,124,992` + `10,125,312` | `232,993` / `24,217` | `0.0000001` / `0.0000015` | `0.0000001` | `P3_gpu=0.5901313`, `fisher_tr=4813.9364` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b5700` Plaq/Holo Gram** | $32^4$, $\beta=5.70$ | `3072x3072x112` | `39,124,992` | `3,641,151` | **`0.0000001`** | **`0.0000001`** | `P3_gpu=0.5493249`, `peierls_d50=1135`, `rms=0.23569` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b5700` 7-Op SD Gram** | $32^4$, $\beta=5.70$ | `1536x1536x112` | `10,125,312` | `40,226` | `0.0000011` | — | `fisher_tr_cpu=4589.99997`, `gpu=4589.99976` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b5850` Plaq/Holo Gram** | $32^4$, $\beta=5.85$ | `3072x3072x112` | `39,124,992` | `55,958` | **`0.0000001`** | **`0.0000001`** | `P3_gpu=0.5748580`, `peierls_d50=979`, `rms=0.23575` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b5850` 7-Op SD Gram** | $32^4$, $\beta=5.85$ | `1536x1536x112` | `10,125,312` | `283,950` | `0.0000017` | — | `fisher_tr_cpu=4887.06983`, `gpu=4887.06960` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b6000` Plaq/Holo Gram** | $32^4$, $\beta=6.00$ | `3072x3072x112` | `39,124,992` | `98,684` | **`0.0000001`** | **`0.0000001`** | `P3_gpu=0.5913283`, `peierls_d50=856`, `rms=0.23564` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b6000` 7-Op SD Gram** | $32^4$, $\beta=6.00$ | `1536x1536x112` | `10,125,312` | `4,951` | `0.0000018` | — | `fisher_tr_cpu=5010.68388`, `gpu=5010.68365` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b6200` Plaq/Holo Gram** | $32^4$, $\beta=6.20$ | `3072x3072x112` | `39,124,992` | `13,816` | **`0.0000001`** | **`0.0000001`** | `P3_gpu=0.6127864`, `peierls_d50=742`, `rms=0.23574` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| **`L32_b6200` 7-Op SD Gram** | $32^4$, $\beta=6.20$ | `1536x1536x112` | `10,125,312` | `3,590` | `0.0000014` | — | `fisher_tr_cpu=5375.80948`, `gpu=5375.80924` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |

- **Kernel Telemetry across all 3 BOARD bursts:** `PID_PRE=137194`, `PID_POST=137194`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_BASE=1607`, `DMESG_AFTER=1607`.
- **Haar Holonomy Check:** Theoretical off-diagonal RMS for random $SU(3)$ link-path overlaps is $1/\sqrt{18} = 0.235702$; live SM121 silicon returned `0.23564..0.23575` across all four $32^4$ betas.

---

## 2. Live $32^4 \to 16^4 \to 8^4 \to 4^4$ Multi-Step Balaban RG & 7-Op Non-Local Remainder

Measured on $L = 32^4$ (`1,048,576` sites, `4,194,304` $SU(3)$ links, `12,582,912` bare plaquettes per $\beta$, `unit_err = 0.000000`):

| $\beta$ | Scale $k$ (Box) | $P_3$ | $c_3^{(k)}$ (5-op) | $c_R^{(k)}$ | $c_{Cr}^{(k)}$ | $c_{2\times 2}^{(k)}$ (7-op) | $c_{1\times 3}^{(k)}$ (7-op) | $\eta_{\text{nl}} = \frac{\sqrt{c_{22}^2+c_{13}^2}}{|c_3|}$ | 5-op SD Res. |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **5.70** | $k=0$ ($32^4$) | `0.554927` | `5.5904` | `-0.0788` | `+0.0467` | `+0.0867` | `-0.0342` | **`0.0167`** | `0.0057` |
| **5.70** | $k=1$ ($16^4$) | `0.337127` | `3.9370` | `-0.2371` | `+0.3458` | `+0.0895` | `+0.0223` | **`0.0234`** | `0.0139` |
| **5.70** | $k=2$ ($8^4$) | `0.087025` | `1.4163` | `+0.0232` | `+0.0495` | `+0.0205` | `-0.0176` | **`0.0191`** | `0.0451` |
| **5.70** | $k=3$ ($4^4$) | `0.018897` | **`0.3455`** | `-0.0558` | `+0.0072` | `-0.0831` | `+0.0100` | `0.2422` (small $4^4$ $c_3$) | `0.3961` |
| **5.85** | $k=0$ ($32^4$) | `0.577115` | `5.9262` | `+0.0186` | `-0.0572` | `-0.0488` | `+0.0226` | **`0.0091`** | `0.0032` |
| **5.85** | $k=1$ ($16^4$) | `0.390351` | `4.3979` | `-0.2489` | `+0.2965` | `+0.0805` | `-0.0127` | **`0.0185`** | `0.0092` |
| **5.85** | $k=2$ ($8^4$) | `0.143106` | `2.0592` | `-0.0020` | `+0.2019` | `+0.0659` | `-0.0060` | **`0.0322`** | `0.0379` |
| **5.85** | $k=3$ ($4^4$) | `0.031525` | **`0.5411`** | `-0.0637` | `+0.0468` | `+0.0177` | `+0.0491` | `0.0965` | `0.3122` |
| **6.00** | $k=0$ ($32^4$) | `0.594395` | `5.8665` | `+0.0228` | `+0.0134` | `+0.0967` | `+0.0083` | **`0.0165`** | `0.0042` |
| **6.00** | $k=1$ ($16^4$) | `0.427872` | `4.6277` | `-0.2574` | `+0.2894` | `+0.1287` | `-0.0116` | **`0.0279`** | `0.0117` |
| **6.00** | $k=2$ ($8^4$) | `0.193130` | `2.4489` | `-0.0557` | `+0.2656` | `+0.0516` | `-0.0028` | **`0.0211`** | `0.0190` |
| **6.00** | $k=3$ ($4^4$) | `0.038943` | **`0.6537`** | `-0.0492` | `+0.0845` | `-0.0090` | `+0.0358` | `0.0565` | `0.1736` |
| **6.20** | $k=0$ ($32^4$) | `0.613996` | `6.1021` | `-0.0490` | `+0.0332` | `-0.0747` | `-0.0252` | **`0.0129`** | `0.0034` |
| **6.20** | $k=1$ ($16^4$) | `0.469070` | `5.0427` | `-0.2601` | `+0.2825` | `+0.0467` | `+0.0314` | **`0.0112`** | `0.0053` |
| **6.20** | $k=2$ ($8^4$) | `0.249036` | `2.8451` | `-0.0293` | `+0.3882` | `-0.0442` | `-0.0084` | **`0.0158`** | `0.0104` |
| **6.20** | $k=3$ ($4^4$) | `0.059832` | **`0.9950`** | `-0.0440` | `+0.0718` | `-0.0872` | `+0.0039` | `0.0877` | `0.1524` |

- **Cluster-Radius Entry:** Starting at $\beta = 5.70$ on $32^4$, 3 Balaban blocking steps contract $c_3: 5.590 \to 3.937 \to 1.416 \to \mathbf{0.3455} < \beta_{\text{FP}}^{SU(3)} = 0.4705$ (directly inside Track 2's rigorous pure-Wilson cluster-expansion region!).
- **Non-Local Remainder Control:** Across ALL 12 points in $k \in \{0, 1, 2\}$ ($32^4 \to 16^4 \to 8^4$), $\eta_{\text{nl}} \in [0.0091, 0.0322] < 3.3\%$.

---

## 3. Live 113.2M-Plaquette Peierls Large-Field Defect Tail ($32^4$ + $16^4$)

Measured $\mathbb{P}_\beta\!\left(1 - \frac{1}{3}\operatorname{Re}\operatorname{Tr} U_p \ge \delta\right)$ across `50,331,648` live $32^4$ plaquettes (`12,582,912`/$\beta$) AND `62,914,560` live $16^4$ plaquettes (`15,728,640`/$\beta$):

| $\beta$ | Volume | $N_{\text{plaq}}$ | $\delta = 0.20$ | $\delta = 0.40$ | $\delta = 0.50$ | $\delta = 0.60$ | $\delta = 0.75$ | $\delta = 1.00$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **5.70** | $32^4$ | `12,582,912` | `0.90341131` | `0.53313955` | `0.35132718` | `0.21258704` | `0.08621883` | **`0.01237082`** |
| **5.85** | $32^4$ | `12,582,912` | `0.88848519` | `0.49171742` | `0.30995472` | `0.17826390` | `0.06621838` | **`0.00799775`** |
| **6.00** | $32^4$ | `12,582,912` | `0.87505929` | `0.45700733` | `0.27729599` | `0.15271370` | `0.05269742` | **`0.00546837`** |
| **6.20** | $32^4$ | `12,582,912` | `0.85737443` | `0.41583625` | `0.24017557` | `0.12518160` | `0.03948991` | **`0.00339190`** |
| **5.70** | $16^4$ | `15,728,640` | `0.90545038` | `0.53941987` | `0.35799026` | `0.21846860` | `0.08994249` | `0.01340154` |
| **5.85** | $16^4$ | `15,728,640` | `0.88908984` | `0.49322402` | `0.31143646` | `0.17959506` | `0.06697667` | `0.00814330` |
| **6.00** | $16^4$ | `15,728,640` | `0.87544066` | `0.45776647` | `0.27788048` | `0.15330041` | `0.05308882` | `0.00551256` |
| **6.20** | $16^4$ | `15,728,640` | `0.85727514` | `0.41581071` | `0.24015026` | `0.12525768` | `0.03949286` | `0.00338860` |

- Deep large-field suppression ratio at $\delta = 1.00$ across $\Delta\beta = 0.50$: **`3.65x`** (`0.01237082 -> 0.00339190`, effective Peierls slope $\alpha = -\frac{1}{0.50}\ln\frac{0.00339190}{0.01237082} = 2.588$).
- Thermodynamic limit $16^4 \leftrightarrow 32^4$ convergence at $\beta = 6.20, \delta = 1.00$: **`0.097%`** difference (`0.00338860` vs `0.00339190`).

---

## 4. Live $16^4$ Continuum Mass Scaling ($a\sqrt{\sigma}$ and $a m_{0^{++}}$, 20-Block Jackknife)

Measured on $L = 16^4$ (`nTherm=20`, `nMeas=40` APE4/8/12 glueball + `20` smeared Wilson-loop snapshots, `unit_err=0.000000`, temporal links unsmeared for exact reflection positivity):

| $\beta$ | $P_3^{\text{bare}}$ ($16^4$) | $a\sqrt{\sigma}$ (`CREUTZ 4,4`) | $a\sqrt{\sigma}$ (`CREUTZ 5,4`) | $a\sqrt{\sigma}$ Lit. | `APE12` $a m_{0^{++}}(0\to 1)$ | Honest Diagnostics |
|---:|---:|---:|---:|---:|---:|---|
| **5.70** | `0.551239` | **`0.3943 ± 0.0266`** | `0.2935 ± 0.0600` (`4,3`: `0.4097 ± 0.0106`) | `0.388` | *(autocorr plateau)* | `C(2..8)=1.6e-6` (`3.7σ`) due to crossover $\tau_{\text{int}}$ over 40 consecutive sweeps; Creutz `4,4` matches lit within `0.2σ` |
| **5.85** | `0.576288` | **`0.3041 ± 0.0086`** | **`0.2638 ± 0.0210`** (`5,3`: `0.2885 ± 0.0074`) | `0.283` | `0.6589 ± 0.0808` (`APE4`: `0.9416 ± 0.1290`) | Clean decay to zero at $t \ge 4$; Creutz matches lit within `0.8σ` |
| **6.00** | `0.594023` | **`0.2605 ± 0.0081`** | **`0.2265 ± 0.0125`** (`5,3`: `0.2486 ± 0.0051`) | `0.219` | **`0.9001 ± 0.1112`** (`cosh`: `1.0142`) | Clean decay to zero at $t \ge 4$; $m_{0^{++}}/\sqrt{\sigma} = \mathbf{3.97 \pm 0.54}$ (lit `3.55..3.70`, within `0.7σ`!) |
| **6.20** | `0.614004` | **`0.2226 ± 0.0046`** | **`0.1850 ± 0.0080`** (`5,5`: `0.1875 ± 0.0209`) | `0.161` | `1.3091 ± 0.1523` (`d=1->2`: `1.239 ± 0.476`) | Clean decay to zero at $t \ge 3$; `APE12` still UV-rich at $a=0.068\text{ fm}$ (upper-bound effective mass); Creutz scales down `1.77x` |

---

## 5. Verbatim Lean 4.36.0 Axiom Audit (`19/19` Declarations, `0 sorry`, `0 native_decide`)

Verified on both Spark Lean `4.36.0` and MacBook Lean (`proofs/YangMillsSu3Gb10Sm121ScalingLaw.lean`, `0` errors, `0` warnings):

```text
'YangMillsSu3Gb10Sm121ScalingLaw.ozaki3_exact_algebraic_decomposition' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.ozaki3_list_dot_exact' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.su3_trace_isometry_and_defect_nonneg' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.su3_peierls_defect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.gb10_sm121_v5_geometry_and_scope_safe' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.live_sm121_ozaki3_parity_beats_raw_bf16' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.live_32_balaban_rg_contraction_and_nonlocal_bound' depends on axioms: [propext]
'YangMillsSu3Gb10Sm121ScalingLaw.live_50m_peierls_defect_tail_suppression' depends on axioms: [propext]
'YangMillsSu3Gb10Sm121ScalingLaw.live_16_continuum_scaling_and_thermodynamic_limit' depends on axioms: [propext]
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_01_ozaki_missing_cross_term' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_02_nonunitary_trace_violates_bound' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_03_cached_slice_below_30gib' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_04_vram_overlap_collision' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_05_microkernel_512b_fails_full_workload' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_06_raw_bf16_fails_fp32_parity_gate' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_07_anti_contraction_rg_fails' depends on axioms: [propext]
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_08_nonlocal_blowup_fails_ceiling' does not depend on any axioms
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_09_anti_peierls_tail_fails' depends on axioms: [propext]
'YangMillsSu3Gb10Sm121ScalingLaw.neg_ctrl_10_zero_gap_scaling_fails' does not depend on any axioms
```
