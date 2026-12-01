---
audit_metadata:
  date: "2026-12-01"
  repo: "omega-principia"
  component: "OMSC01 ABC-Frey-Szpiro-BSD Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/AbcFreySzpiroCollider.lean"
    theorems_verified: 20
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_1_noncoprime_fails_semistability"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_2_wrong_c6_sign_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_3_v2_eq_3_fails_minimal_div_4096"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_4_reyssat_bogus_q_gt_2_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_5_corrupted_syzygy_1727_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_1_noncoprime_fails_semistability"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_2_wrong_c6_sign_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_3_v2_eq_3_fails_minimal_div_4096"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_4_reyssat_bogus_q_gt_2_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_5_corrupted_syzygy_1727_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
---

# OMSC01 ABC–Frey–Szpiro–BSD Collider Receipt (`2026-12-01`, Paper #50)

- **Live Zenodo Publication:** DOI `10.5281/zenodo.24710168` — https://zenodo.org/records/24710168 (HTTP `200 OK`, Zenodo-only).
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_abc_frey_szpiro_bsd_collider.om`, `src/omsci_abc_frey_szpiro_bsd_collider_20core.om`, `src/omsci_abc_frey_szpiro_bsd_collider_publish.om`) — **zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python, zero CUDA**.
- **Built-In Live-Counted Oracles (`0` mismatches):**
  - Dokchitser $t$-invariance ($F(1/t) = w(E) t^2 F(t)$ at $t = 1.25$) locking exact conductor $N(E_{a,b,c})$ and global root number $w(E_{a,b,c})$ across all five $v_2(b) \in \{1, 2, 3, 4, 5\}$ regimes plus Cremona `17a` (`(-1,-16,-17)`, $N=17$), conductor `57` (`(3,16,19)`), and Reyssat's curve (`(-6436341,-2,-6436343)`, $N=240{,}672$): **`28 / 28` PASS (`0` mismatches)**.
  - Strong-BSD rank-$0$ Tamagawa oracle across all five $v_2(b) \in \{1, 2, 3, 4, 5\}$ regimes (locking $c_2 \in \{1, 2, 4, 2v_2(b)-8\}$ and $|\mathrm{Sha}|_{\mathrm{an}} = 4 = 2^2$ on `(23,24,47)`): **`16 / 16` PASS (`0` mismatches)**.
  - Exact 384-bit integer syzygy $c_4^3 - c_6^2 = 1728\Delta$ over $\mathbb{Z}$: **`81 / 81` portable** and **`156 / 156` 20-core PASS (`0` mismatches)**.
  - Self-certifying $p = 2$ Tate local duality ($|H_2|\cdot |H'_2| = 8$, $(H_2, H'_2)_2 = +1$) and 2-isogeny parity ($w(E) = (-1)^{r_2}$): **`81 / 81` portable** and **`156 / 156` 20-core PASS (`0` mismatches)**.
- **20-Core Grace ARMv9 Deep Sweep (`receipts/abc_frey_szpiro_bsd_20core_run.txt`, `12,030 ms`):**
  - Smooth/powerful lattice sieve up to $c \le 10^{16}$ organically harvests **`128` unique $q > 1.25$ triples** (`17` with $q > 1.40$, `3` with $q > 1.50$, `1` with $q > 1.60$), reaching $\max q = 1.629911$ (Reyssat), $\max \sigma = 7.260$, $\max \prod c_p = 81{,}920$, and $\max r_2 = 6$.
  - **Reyssat's Record Curve** ($2 + 3^{10}\cdot 109 = 23^5$, $q = 1.629911$): $N = 240{,}672$, $\sigma = 5.396$, $\prod c_p = 800$, $|E_{\mathrm{tors}}| = 4$, $w = -1$, $r_2 = 1$, $L'(E, 1) = 11.176 \implies$ **exact analytic and algebraic rank $1$**.
  - **Extremal Szpiro $> 7$ & Nontrivial $|\mathrm{Sha}| \in \{4, 9, 16\}$ Witnesses:**
    - $7168 + 5^7 = 85293$ ($q = 1.435005$, $N = 2{,}730$): peak $\sigma = 7.260$, $|\mathrm{Sha}| = 1.000$.
    - $7^3 + 3^{10} = 2^{11}\cdot 29$ ($q = 1.547075$, $N = 1{,}218$): $\sigma = 7.049 > 7$ (kernel-proved in Lean 4!), $\prod c_p = 1{,}120$, $|\mathrm{Sha}| = 1.000$.
    - $3200 + 7^6\cdot 41 = 13^6$ ($q = 1.461923$, $N = 37{,}310$): $\sigma = 6.854 > 6$, $r_2 = 2$, $L(E,1) = 3.528$, **$|\mathrm{Sha}| = 16.000 = 4^2$**.
    - $1 + 2400 = 7^4$ ($q = 1.455673$, $N = 210$): $\sigma = 4.785$, $r_2 = 2$, $L(E,1) = 2.051$, **$|\mathrm{Sha}| = 4.000 = 2^2$**.
    - $1 + 19140624 = 5^8\cdot 7^2$ ($q = 1.439062$, $N = 57{,}435$, $v_2(b) = 4$ good reduction at $2$): **$r_2 = 0$**, $L(E,1) = 1.447$, strictly **3-primary $|\mathrm{Sha}| = 9.000 = 3^2$**.
  - **Goldfeld–Szpiro Inversion (Extremal $q > 1.40$ vs. Conductor-Matched Typical Frey Curves):**
    - 20-Core ($n=15$ vs. $n=5$): $\bar{\sigma} = 5.808$ vs. $2.070$ (`2.81×`), $\overline{\prod c_p} = 962$ vs. $76$ (`12.66×`), $\bar{r}_2 = 0.600$ vs. $2.000$ (`3.33×` lower!).
    - Portable ($n=10$ vs. $n=11$): $\bar{\sigma} = 5.675$ vs. $2.204$ (`2.57×`), $\overline{\prod c_p} = 452$ vs. $103$ (`4.39×`), $\bar{r}_2 = 0.700$ vs. $2.181$ (`3.12×` lower!).
- **Lean 4.36.0 Kernel Proof (`proofs/AbcFreySzpiroCollider.lean`):**
  - **`20/20` theorems PASS** on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, `0` warnings, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`), including universal Weierstrass $b$-invariant & $+32$ $c_6$ derivation, universal syzygy $c_4^3 - c_6^2 = 1728\Delta$, universal Frey–Ribet semistability, universal 2-adic minimalization & $v_2(b)=4$ odd-$\Delta_{\min}$ good reduction, universal $v_2(b)\ge 5$ multiplicative reduction, universal 2-isogeny rank/parity & dual $\Delta_{E'}$, kernel continued-fraction proof of Reyssat's $(23^5)^{27} > 15042^{44}$ ($q > 44/27$), kernel proof of $\sigma > 7$ on $7^3 + 3^{10} = 2^{11}\cdot 29$, extremal $|\mathrm{Sha}| \in \{4, 9, 16\}$ witnesses, and `5` broken-model negative controls (`neg_ctrl_*`) refuted.
- **3-Node Bit-Exact `OMSC01` Capsule (`paper/abc_frey_szpiro_bsd_collider.omp`, `672` bytes):**
  - `SHA-256: 132e243d91273d8d0ccaa1dcffbb0014cf825d47cd188a5f681195b543d1d9a1`, `omh08_x0=0xc751a76bd25ddb10`, `root_digest=0xbaa40a243bfb6f5c`.
  - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`); verified by `omsci_core` (`VERI`), `tectonic` (`0` overfull hboxes), and `4/4` runtime negative controls PASS (`rc=61`, `rc=64`, wrong $c_6$ sign, non-coprime `(3,6)`).
- **Honest Mathematical Scope Boundary:**
  - Finite smooth/powerful sieves up to $c \le 10^{16}$ and exact Frey–BSD dissections establish concrete extremal Szpiro, Tamagawa, rank, and $|\mathrm{Sha}|_{\mathrm{an}}$ witnesses without claiming a proof of the $abc$ or Szpiro conjectures.
