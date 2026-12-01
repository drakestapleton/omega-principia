---
audit_metadata:
  date: "2026-11-30"
  repo: "omega-principia"
  component: "OMSC01 Non-CM Higher Hecke-Power Murmuration Harmonics & Lang-Trotter BSGS Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdNoncmMurmurations.lean"
    theorems_verified: 17
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_q2_coprime6_required_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_q3_coprime6_required_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_q5_additive_breaks_squarefree_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_broken_syzygy_1727_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_broken_mod5_supersingular_p7_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_broken_hasse_u2_ceiling_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_q2_coprime6_required_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_q3_coprime6_required_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_q5_additive_breaks_squarefree_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_broken_syzygy_1727_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_broken_mod5_supersingular_p7_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_broken_hasse_u2_ceiling_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
---

# OMSC01 Non-CM Higher Hecke-Power Murmuration Harmonics & Lang–Trotter BSGS Collider Receipt (`2026-11-30`)

- **Live Zenodo Publication:** DOI `10.5281/zenodo.24707346` — https://zenodo.org/records/24707346 (HTTP `200 OK`, Zenodo-only).
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_bsd_noncm_murmuration_harmonics.om`, `src/omsci_bsd_noncm_murmuration_harmonics_20core.om`, `src/omsci_bsd_noncm_murmuration_harmonics_publish.om`) — **zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python, zero CUDA**.
- **20-Core Grace ARMv9 Deep Sweep (`receipts/bsd_noncm_20core_run.txt`, `17,315 ms`):**
  - **Quadratic Cancellation-Band Non-CM Semistable Corpus ($N = |\Delta| \in [2^{11}, 2^{20}]$, square-free, $\gcd(6,N)=1$, deduplicated by exact $(c_4, c_6, \Delta)$):**
    - **`32,547`** genuinely distinct non-CM semistable curves (`w_pos = 16,339`, `w_neg = 16,208`; `om1 = 9,157`, `om2 = 15,364`, `om3+ = 8,026`; `1,655` curves in $N \in [2^{11}, 2^{15}]$).
  - **Built-In Oracles (`0` mismatches):**
    - BSGS $O(p^{1/4})$ vs. Legendre `qr_tbl` across `300 < p <= 5,000` ($p \nmid N$) on `11a1, 37a1, 389a1, 5077a1` + 6 harvested semistable curves: **`6,065 / 6,065` live-counted PASS (`0` mismatches)** (portable engine: `963 / 963` live-counted PASS).
    - Dokchitser–Fricke modular $t$-invariance ($F(1/t) = w(E) t^2 F(t)$ at $t = 1.25$) across `37a1, 389a1, 5077a1` + composite $\omega(N) \in \{2, 3, 4\}$ curves: **`8 / 8` PASS (`0` mismatches)**.
    - Unweighted Sato–Tate orthogonality across `9,949,201` samples: $\mathbb{E}[U_1] = -0.007$, $\mathbb{E}[U_2] = 0.000$, $\mathbb{E}[U_3] = 0.000$.
  - **Higher Hecke-Power Murmuration Waves ($x_k = p^k / N$, `40` bins each):**
    - **$M_1(x_1 = p/N)$ on $[0, 2.0)$ (`1,655` curves):** `true_range = [-23, +27]` milli, `7` zero crossings, `rms_true = 13` milli vs. shuffled-$w$ null `[-8, +5]` milli, `rms_shuf = 2` milli (**`6.5x` RMS SNR**).
      - Dyadic conductor octave universality (`[2^11, 2^12)..[2^14, 2^15]`): `r(oct0,oct1) = 0.804`, `r(oct1,oct2) = 0.881`, `r(oct2,oct3) = 0.873`, `r(oct0,oct3) = 0.843`.
      - Prime-factor multiplicity universality: `r(om1,om2) = 0.913`, `r(om1,om3+) = 0.858`.
    - **$M_2(x_2 = p^2/N)$ on $[0, 4.0)$ (`32,547` curves):** Bin-0 ($x_2 \in [0, 0.1)$, `n = 1,355,098`) shows `+5` milli vs. `0` shuffled (`+5.8σ`), while higher bins decay into the statistical noise floor (`true_range = [-7, +6]`, `shuf_range = [-7, +9]`, `rms_true = 3` vs. `rms_shuf = 3` milli; decayed $M_2(p/N)$ tail `true_range = [-5, +7]` vs. `shuf_range = [-5, +3]` milli, `16` crossings, `rms_true = 2` vs. `rms_shuf = 2` milli, bin-0 `+1 / 0`).
    - **$M_3(x_3 = p^3/N)$ on $[0, 4.0)$ (`32,547` curves):** Bin-0 ($x_3 \in [0, 0.1)$, `n = 271,308`) shows `+8` milli vs. `0` shuffled (`+4.2σ`), while higher bins fall into the noise floor (`true_range = [-26, +26]`, `shuf_range = [-18, +21]`, `rms_true = 11` vs. `rms_shuf = 9` milli).
  - **Lang–Trotter Supersingular Prime Companion ($X = 10^7$, `664,577` primes via 20-core BSGS):**
    - `11a1`: `pi_ss = 291`, `max_ss_p = 9,956,909`, `C_emp = 1.483`, **`mod5_11a1_violations = 0`**.
    - `37a1`: `pi_ss = 212`, `max_ss_p = 9,898,697`, `C_emp = 1.080`.
    - `389a1`: `pi_ss = 240`, `max_ss_p = 9,981,151`, `C_emp = 1.223`.
    - `5077a1`: `pi_ss = 241`, `max_ss_p = 9,923,671`, `C_emp = 1.228`.
- **Lean 4.36.0 Kernel Proof (`proofs/BsdNoncmMurmurations.lean`):**
  - **`17/17` theorems PASS** on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, `0` warnings, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`), including universal 5-variable Weierstrass syzygy, universal square-free non-CM semistability, universal Eichler–Selberg scaling threshold, universal Hasse-to-Chebyshev $U_2/U_3$ bounds, universal 5-torsion supersingular obstruction, concrete Cremona witnesses (`11a1, 37a1, 37b2, 389a1, 5077a1`), and `6` broken-model negative controls (`neg_ctrl_*`) refuted (including concrete $q=5$ additive Weierstrass curve `[0,0,0,5,0]`).
- **3-Node Bit-Exact `OMSC01` Capsule (`paper/bsd_noncm_murmuration_harmonics.omp`, `672` bytes):**
  - `SHA-256: 682bf31298eef51ba936fab01aba143bb0a412bbdb57b7f7be07c21da3f329db`, `omh08_x0=0x6713052c8e412ccc`, `root_digest=0x922343072a78eec3`.
  - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`, `1.35 s`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`); verified by `omsci_core` (`VERI`), `tectonic` (`0` overfull hboxes), and `4/4` runtime negative controls PASS (`rc=61`, `rc=64`, `1727` syzygy refusal, `p=7` mod-5 refusal).
- **Honest Mathematical Scope Boundary:**
  - Finite-family murmuration and Lang–Trotter sweeps provide exact empirical measurements, universal algebraic/Chebyshev bounds, and honest null-control ceilings without claiming an analytic proof of the general murmuration or Lang–Trotter conjectures for all elliptic curves.
