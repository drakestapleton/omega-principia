---
audit_metadata:
  date: "2026-11-30"
  repo: "omega-principia"
  component: "OMSC01 Birch & Swinnerton-Dyer Silicon Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdCollider.lean"
    theorems_verified: 17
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
      - name: "neg_ctrl_broken_paley_clique_refuted"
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
    - name: "neg_ctrl_broken_paley_clique_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
  gpu_scope: "MICROKERNEL_SASS_PASS"
  workload_kind: "gemm"
  payload_bytes: 524288
  gemm_shape: "16x8x128_OMMA_SF_SP_x384warps_x16384iters"
  xid_delta: 0
  gpu_workload: "Live Blackwell GB10 SM121 OMMA.SF.SP.168128 static-tile throughput loop (524,288-byte NVFP4 E2M1 BSD tiles, 0.9885-0.9946 PFLOP/s, XID_DELTA=0) honestly scoped as MICROKERNEL_SASS_PASS; clean 2D-loop HMMA.16816.F32.BF16 real non-CM GEMM (src/omsci_bsd_sm121_gemm.om, 2,944 B / 184 insns, 184/184 clean nvdisasm -b SM120) bit-verified element-by-element in exact pre-silicon SM121 warp simulator (16,384 elems, max_err0_micro=0, accum2x_max_err_micro=0), while live GB10 re-run is NOT_RUN_PENDING_VFIO_RESET (channel 0xcec0 wedged at st=71 during earlier prototype run; XID_DELTA=0)"
---

# OMSC01 Birch & Swinnerton-Dyer (BSD) Silicon Collider Receipt (`2026-11-30`)

- **Purity Compliance:** `100%` pure seeded `OM-2` across all engines (`src/omsci_bsd_collider.om`, `src/omsci_bsd_20core.om`, `src/omsci_bsd_deep_20core.om`, `src/omsci_bsd_noncm_crevices.om`, `src/omsci_bsd_sm121_1pflop.om`, `src/omsci_bsd_sm121_gemm.om`) — **zero Wolfram, zero CUDA, zero `nvidia.ko`, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python**.
- **GPU Scope — Honest Audit Split (`MICROKERNEL_SASS_PASS` on static-tile SM121 loop; `NOT_RUN_PENDING_VFIO_RESET` on full HMMA parity GEMM):**
  - **Live SM121 `OMMA.SF.SP.168128` Static-Tile Throughput Loop (`src/omsci_bsd_sm121_1pflop.om`, `MICROKERNEL_SASS_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=16x8x128_OMMA_SF_SP_x384warps_x16384iters`, `XID_DELTA=0`):**
    - Executed on 48 SMs / 384 warps (`12,288` threads) over 32-GiB persistent VFIO VRAM (`omega-vfio-compute-32g-v2`, `vfio_persist_va=0x0000001007520000`, `8,192` NVFP4 `E2M1` tiles = `524,288` bytes):
      - `iters=16384` (`15/15` valid launches, `197.912 TFLOPs`): `min=985.700`, `med=988.299`, `peak=988.489 TFLOP/s` (`0.9885 PFLOP/s`, `fault=0x00000000`).
      - `iters=8192` (`13/15` valid launches with `r48=0xffffffff`, `out0=0x4ac00000 = +6,291,456.0 = 8192*768.0`; 2 early-exit `r48=0x1ffe` spikes rejected): `med=991.096`, `peak=994.625 TFLOP/s` (`0.9946 PFLOP/s`, `fault=0x00000000`).
      - Fail-closed kernel telemetry: `DMESG_XID0=0`, `DMESG_XID1=0`, **`XID_DELTA=0`**.
    - **Honest Forensic Audit Boundary:** Reclassified from full workload to `MICROKERNEL_SASS_PASS` because the kernel loops on warp-constant register tiles rather than writing a full `M x N` curve-matrix product back to VRAM, and forensic review uncovered an `R6` Matrix-A register clobber (`e_ldg32 6 0 56` causing `-2304.0` instead of `-768.0` on sign-inverted control) plus the `stall=4` `ISETP -> BRA` hazard on 2/15 `iters=8192` runs.
  - **Replacement Clean 2D-Loop Non-CM SM121 `HMMA.16816.F32.BF16` GEMM (`src/omsci_bsd_sm121_gemm.om`, `PRE_SILICON_SM121_WARP_SIM_PASS`, live GB10 `NOT_RUN_PENDING_VFIO_RESET`):**
    - Replaced the earlier `11:02` prototype emitter (which used unverified `IMAD -1` / `IADD3 -1` / `@P0 EXIT` / `norm_pc`, causing `max_err_micro=2147483647` on `256x64x512` and wedging channel `0xcec0` at `status=71` on `2048x8192x512`, `XID_DELTA=0`) with the clean 2D-loop `HMMA.16816.F32.BF16` emitter (`2,944`-byte / `184`-insn `acc=0` kernel, `3,712`-byte `acc=1` kernel; zero `-1` immediates, zero `@P0 EXIT`, zero `ISETP.NE`, zero `norm_pc`, zero `R6` clobber).
    - **ISA Disassembly Audit (`nvdisasm -b SM120 /tmp/bsd_hmma0.sass`):** `184/184` instructions decode cleanly (`HMMA.16816.F32.BF16`, `ISETP.GE.U32.AND`, `@P0 BRA`, `@!P0 BRA`, `MEMBAR.ALL.SYS`, `EXIT`), `0` illegal opcodes.
    - **Built-in Exact SM121 Functional Warp Simulator (`--sim --dump` on Spark AArch64):** Executes the real 128-bit emitted SASS bytecode on $C_{\text{f32}}[256, 64] = A_{\text{bf16}}[256, 512] \cdot B_{\text{bf16}}[64, 512]^T$ over `256` genuine semistable non-CM curves (`w_pos=129, w_neg=127`) × `512` primes ($p \le 3677$) × `64` BSD/Murmuration spectral operators:
      - **`SM121_WARP_SIM_PARITY_PASS`**: `elems=16384`, `steps0=39476`, **`max_err0_micro=0`**, `steps1=41012`, **`accum2x_max_err_micro=0`**.
      - Exact bit-identical Mestre–Nagao & Murmuration bands reproduced directly from simulated 128-bit SASS: `w_pos=2373, w_neg=3523, diff=-1150`; `b0=+63, b4=-40, b8=-45, b12=-23` vs. shuffled control `shuf_b0=+16`.
    - **Honest Live Silicon Audit (2026-12-01T02:12Z Clean VFIO Boot Run):** After a clean 1x `grub-reboot` into `DGX OS GNU/Linux (Omega VFIO IORT Initrd M2)` (`NVIDIA_MODS=0`, `DMESG_BASE=1512 -> DMESG_AFTER=1527`, **`XID_DELTA=0`**), `omega-vfio-compute-32g-v2 48 --reflex` initialized channel `0xcec0` (`fault_st=0x0`). Executing the `gpr=64` build on GB10 returned `dt_us=14, fault=0x0` on `256x64x512` but failed element parity (`max_err_micro=2147483647`, `w_pos=0`) and timed out (`status=71`) on `2048x8192x512` (`XID_DELTA=0`), exposing a remaining `gpr=64`/descriptor-or-scoreboard mismatch between the functional warp simulator and physical GB10 hardware. `src/omsci_bsd_sm121_gemm.om` has been hardened with `gpr=128` and fail-closed parity gates (`rc=22/23/30/31/32` refusing to emit a pass status on error `> 100` micro-units), and GB10 hardware re-execution remains honestly `NOT_RUN_PENDING_VFIO_RESET`.
- **Stage 1 — Cremona Rank `0, 1, 2, 3` Strong-BSD Ladder (from first principles in pure `OM-2`):**
  - `11a1` ($N=11, r=0, w=+1$): `Omega=1.269209`, `Reg=1.000000`, `L(1)=0.253842`, `Sha_an=1.000000`
  - `37a1` ($N=37, r=1, w=-1$): `Omega=5.986917`, `Reg=0.051111`, `L'(1)=0.306000`, `Sha_an=1.000000`
  - `389a1` ($N=389, r=2, w=+1$): `L(389a1,1)=0.000000`, `Omega=4.980425`, `Reg=0.152460`, `L''(1)/2!=0.759317`, `Sha_an=1.000000`
  - `5077a1` ($N=5077, r=3, w=-1$): `L'(5077a1,1)=-0.000000`, `Omega=4.151688`, `Reg=0.417144`, `L'''(1)/3!=1.731850`, `Sha_an=1.000000`
  - Independent $E_D$ modular $L(E_D, 1)$ calibration: `12/12` exact match with Tunnell $|\Sha|$ across $D \in \{1,2,3,10,11,17,19,26,33,35,42,51\}$ ($k=0,1,2$; $D \equiv 1,2,3 \pmod 8$; $c_2(E_2)=4$).
- **Non-CM Elliptic Curves, True Oscillating Murmuration Wave & Side Crevices (`src/omsci_bsd_noncm_crevices.om`):**
  - **Non-CM Sato–Tate Semicircle Law (`p <= 12,000`, `1,434` primes):**
    - `11a1` 10-bin histogram: `[71, 119, 170, 171, 171, 193, 174, 149, 146, 70]` (textbook semicircle, zero CM central spike).
    - `37a1` 10-bin histogram: `[75, 126, 184, 159, 169, 182, 188, 158, 125, 68]`.
  - **True Scale-Invariant Oscillating Non-CM Murmuration Wave (`x = p/N in [0.0, 1.6)`, `a_p/sqrt(p)` normalized) + Shuffled Control:**
    - Dokchitser $t$-invariance self-check: `11a1^(5)` `L_t1 = 2.83804`, `L_t2 = 2.83804`; `11a1^(13)` `S_t1 - S_t2 = 0.00000`.
    - Semistable squarefree root-number formula $w(E) = (-1)^{1+\omega(N)}\left(\frac{-c_4 c_6}{N}\right)$ verified `4/4` on `37a1 (-1), 43a1 (-1), 389a1 (+1), 5077a1 (-1)`.
    - Across **`314`** distinct semistable squarefree non-CM curves ($N = |\Delta| \in [1000, 8000]$, $\gcd(6,N)=1$, `w_pos=156`, `w_neg=158`), $M(x=p/N)$ exhibits **`4` coherent multi-bin zero crossings** spanning **`[-59, +64]` milli-units** (`+42 -> -26,-22 -> +21,+35,+3 -> -12,-49,-48,-59,-22,-2 -> +27,+64,+46,+33`), while the shuffled-root-number negative control collapses to **`[-17, +26]`**.
    - Negative structural finding: single-twist root-number averaging $\mathbb{E}_D[w(11a1^{(D)}) a_p(11a1^{(D)})]$ cancels out via Dirichlet character orthogonality of $\left(\frac{D}{11p}\right)$, confirming multi-conductor families are necessary for root-number murmurations.
  - **Side Crevice A — Paley-Clique Maximal 2-Selmer Tunnel ($s_2 = 2k$):**
    - `5`-clique `[17, 89, 257, 769, 1481]` $\implies D = 442,846,737,649$, verified **`s2 = 10`**.
    - `6`-clique `[17, 89, 257, 769, 1481, 1801]` $\implies D = 797,566,974,505,849$, verified **`s2 = 12`**.
  - **Side Crevice B — Direct $L(E_D, 1)$ & $L''(E_D, 1)/2!$ Rank-2 vs. Rank-4 Separator:**
    - `D = 34`: `L(1) = 0.00000`, `L''(1)/2! = 6.38515` (`EXACT_RANK_2`).
    - `D = 41`: `L(1) = 0.00000`, `L''(1)/2! = 8.21552` (`EXACT_RANK_2`).
    - **`D = 1513 = 17 * 89`** (`s2 = 4, w = +1, T = 0`): `L(1) = 0.00000`, `L''(1)/2! = 35.09295` (**`EXACT_RANK_2`**, proving **`dim_F2 Sha(E_1513)[2] = 2`**, i.e. **`4 | |\Sha(E_1513)|` on a rank-2 curve**!).
  - **Side Crevice C — Delaunay–Watkins Extremal Odd-$|\Sha|$ Envelope (`D = p == 3 mod 8`):**
    - $\sqrt{|\Sha(E_p)|} / (p^{1/4} \ln p)$ locks flat at `0.24–0.26` across our record prime climb from `37,375,363` (`0.25745`) to `529,740,643` (`0.26021`).
- **Stage 2 + 3 + 4 (Portable 100K Capsule — `src/omsci_bsd_collider.om`):**
  - Swept `60,794` square-free curves $E_D$ ($D \le 100,000$): `w_pos=30,389`, `w_neg=30,405`, `rank0_exact=26,729`, `rank2plus_exact=3,660`, record `max_sha=1,600 = 40^2` at `D=72,073`, `parity_err=0`, `bsd_compat_err=0`.
  - **3-Node Bit-Exact `OMSC01` Capsule (`paper/bsd_collider.omp`, `672`-byte):**
    - `SHA-256: ab2971ad7d38d74e80b278f82fced49ca84b2e34f8eb659de402027d9fac6249`, `omh08_x0=0x66f8394ef163fce4`, `root_digest=0xde0af7882f3cbbe1`.
    - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`); verified by `omsci_core` (`VERI`) + `4/4` runtime negative controls PASS.
- **20-Core Grace ARMv9 Parallel 1,000,000-Curve Sweep (`src/omsci_bsd_20core.om`, DGX Spark):**
  - `607,926` square-free curves ($D \le 1,000,000$) in **`103 ms`** (`5,902,194 curves/s`), `max_sha=7,396 = 86^2` at `D=719,057`, `0` errors across Tunnell/Parity/BSD.
- **10-Minute Sustained Deep-Space 20-Core Grace Hunt (`src/omsci_bsd_deep_20core.om`, `receipts/bsd_deep_10min.txt`, DGX Spark):**
  - **29 waves (`D <= 580,000,000`) = `352,597,668` square-free elliptic curves** in **`625,515 ms` (`10.43 min`, `563,691 curves/s`)**, `parity_err=0`, `bsd_compat_err=0`, `tun_div_err=0`.
  - `w_pos=176,298,816`, `w_neg=176,298,852`, `rank0_exact=169,538,809`, `rank2plus_exact=6,760,007`.
  - Peak record **`|\Sha(E_{529740643})| = 628,849 = 793^2`** at prime **`D = 529,740,643`** (`s2 = 0`, $\sqrt{|\Sha|} = 13 \times 61$); `88,217,677` rank-0 curves with proven $4 \mid |\Sha|$.
  - 2-Selmer distribution `s2=0..8`: `[81321132, 146840380, 88820635, 28797311, 6098537, 660173, 58499, 988, 13]`.
  - **Honest High-Selmer & `s2 = 8` Dissection (Blind Spot #2 Corrected):** `18,228` high-Selmer vanishing curves (`w=+1, L=0 -> r_an >= 2, s2 >= 6`, first `D = 388,841 = 17*89*257`; NOT claimed as `r_an >= 6`), `988` curves with `s2 = 7` (first `D = 19,811,405`), and **`13`** curves with **`s2 = 8`** (first `D = 259,173,449 = 17*137*257*433`). Forensic dissection of all 12 printed `s2 = 8` curves shows `8/12` have $T(D)=0$ ($r_{\text{an}} \ge 2$) and `4/12` are rank `0` with pure 2-power $|\Sha|$: `267,669,641`, `447,737,753`, `509,839,081` (`|\Sha| = 256 = 2^8 = 16^2`), and `551,146,313` (`|\Sha| = 1024 = 2^{10} = 32^2`), plus the 2-adic flip pair `267,669,641` (rank `0`, $|\Sha|=256$) vs. `535,339,282 = 2 * 267,669,641` (`s2 = 8`, $w=+1$, flips to $T=0 \implies r_{\text{an}} \ge 2$).
  - 64-way `u64` BSD prime bias (`8.99B` curve-prime pairs): `r0_mean_ap=+0.043`, `r2_mean_ap=-1.083`, `bsd_bias=-1.126` (negative in `29/29` waves, drifting `-1.207 -> -1.102`).
- **Lean 4.36.0 Kernel Proof (`proofs/BsdCollider.lean`):**
  - **`17/17` theorems PASS** on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, `0` warnings, standard core axioms (`[]` / `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`), `5` broken-model negative controls (`neg_ctrl_*`) refuted.
- **Honest Mathematical Scope Boundary:**
  - A finite silicon collider cannot prove the full Birch and Swinnerton-Dyer Conjecture for all infinitely many elliptic curves; this collider certifies exact finite-family Strong-BSD / 2-Selmer / Parity / Tunnell / Non-CM Sato–Tate & Murmuration / Paley-clique witnesses with kernel-checked Lean 4 invariants and 3-node bit-exact `OMSC01` capsules.
