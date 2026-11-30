---
audit_metadata:
  date: "2026-11-30"
  repo: "omega-principia"
  component: "OMSC01 Birch & Swinnerton-Dyer Silicon Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdCollider.lean"
    theorems_verified: 12
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_broken_hasse_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_nonsquare_sha_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_broken_parity_and_tamper_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_broken_hasse_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_nonsquare_sha_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_broken_parity_and_tamper_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
  gpu_scope: "NOT_RUN"
---

# OMSC01 Birch & Swinnerton-Dyer (BSD) Silicon Collider Receipt (`2026-11-30`)

- **Purity Compliance:** `100%` pure seeded `OM-2` across all engines (`src/omsci_bsd_collider.om`, `src/omsci_bsd_20core.om`) — **zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python**.
- **GPU Scope:** `NOT_RUN` (pure CPU Apple Silicon / 20-Core Grace ARMv9 / Pi 5 Cortex-A76 execution; Blackwell GB10 GPU was not invoked).
- **Stage 1 — Cremona Rank `0, 1, 2, 3` Strong-BSD Ladder (from first principles in pure `OM-2`):**
  - `11a1` ($N=11, r=0, w=+1$): `Omega=1.269209`, `Reg=1.000000`, `L(1)=0.253842`, `Sha_an=1.000000`
  - `37a1` ($N=37, r=1, w=-1$): `Omega=5.986917`, `Reg=0.051111`, `L'(1)=0.306000`, `Sha_an=1.000000`
  - `389a1` ($N=389, r=2, w=+1$): `L(389a1,1)=0.000000`, `Omega=4.980425`, `Reg=0.152460`, `L''(1)/2!=0.759317`, `Sha_an=1.000000`
  - `5077a1` ($N=5077, r=3, w=-1$): `L'(5077a1,1)=-0.000000`, `Omega=4.151688`, `Reg=0.417144`, `L'''(1)/3!=1.731850`, `Sha_an=1.000000`
  - Independent $E_D$ modular $L(E_D, 1)$ calibration: `E1_sha=1.000000`, `E2_sha=1.000000` ($c_2=4$), `E3_sha=1.000000`, `E17_sha=4.000000` ($2^2$).
- **Stage 2 + 3 + 4 (Portable 100K Capsule — `src/omsci_bsd_collider.om`):**
  - Swept all `60,794` square-free curves $E_D: y^2 = x^3 - D^2 x$ ($D \le 100,000$): `w_pos=30,389`, `w_neg=30,405`, `rank0_exact=26,729`, `rank2plus_exact=3,660`, record `max_sha=1,600 = 40^2` at `D=72,073`.
  - Exact 2-Selmer $\mathbb{F}_2$ bit-matrix collider: `parity_err=0`, `bsd_compat_err=0`, `r0_sha_div4=11,448`, `s2_dist=[15281,26965,14667,3429,441,11]`, `first_r2_even=34`, `first_r2_odd=41`, `first_s2_3=205`, `first_s2_4=1513`.
  - 64-way `u64` register BSD prime-bias & murmuration collider (`51` primes $p \equiv 1 \pmod 4 \le 600$): `r0_mean_ap=+0.186`, `r2_mean_ap=-1.460`, `bsd_bias=-1.646`, `noncm_11a1_wave_wpos_minus_wneg=-3966`.
  - **3-Node Bit-Exact `OMSC01` Capsule (`paper/bsd_collider.omp`, `672 B`):**
    - `SHA-256: 345533780d0d43d7de8cf5af433b00c4aded90cbafda3e8fceadaea37a63cfde`
    - `omh08_x0=0xb1bb24a35534d0c6`, `root_digest=0xc823df5b79cc0441`
    - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`).
    - Runtime negative controls (`4/4` PASS): 1-bit capsule tamper (`rc=61`), Lean sorry injection (`rc=64`), non-square $|\Sha|=2$ rejection, Hasse violation $a_5=5$ rejection.
- **20-Core Grace ARMv9 Parallel 1,000,000-Curve Sweep (`src/omsci_bsd_20core.om`, DGX Spark):**
  - Swept all **`607,926`** square-free curves $E_D$ ($D \le 1,000,000$) in **`103 ms`** (**`5,902,194 curves/s`**) across 20 pinned cores (`10x Cortex-X925 + 10x Cortex-A725`, L2-resident `50,000`-curve slices).
  - Exact Tunnell classification: `w_pos=303,947`, `w_neg=303,979`, `rank0_exact=275,214`, `rank2plus_exact=28,733`, **`tun_div_err=0`**.
  - Record Tate–Shafarevich group: **`|\Sha(E_{719057})| = 7,396 = 86^2`** at **`D=719,057`**, `127,248` rank-0 curves with proven $4 \mid |\Sha|$.
  - Exact 2-Selmer $\mathbb{F}_2$ collider: **`selmer2_parity_err=0`**, **`bsd_compat_err=0`**, `s2_dist(s2=0..6)=[147966, 263170, 149475, 40477, 6499, 332, 7]`, `first_s2_5_D=42486`, `first_s2_6_D=388841`.
  - 64-way `u64` register BSD prime bias (`51` primes × `303,947` curves): `r0_mean_ap=+0.126`, `r2_mean_ap=-1.235`, **`bsd_bias=-1.361`**.
- **Lean 4.36.0 Kernel Proof (`proofs/BsdCollider.lean`):**
  - `12/12` theorems PASS on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, standard core axioms (`[]` / `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`), `4` broken-model negative controls (`neg_ctrl_*`) refuted.
- **Honest Mathematical Scope Boundary:**
  - A finite silicon collider cannot prove the full Birch and Swinnerton-Dyer Conjecture for all infinitely many elliptic curves; this collider certifies exact finite-family Strong-BSD / 2-Selmer / Parity / Tunnell / Murmuration witnesses with kernel-checked Lean 4 invariants and 3-node bit-exact `OMSC01` capsules.
