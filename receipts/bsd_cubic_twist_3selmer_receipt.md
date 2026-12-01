---
audit_metadata:
  date: "2026-12-01"
  repo: "omega-principia"
  component: "OMSC01 Cubic-Twist 3-Isogeny Descent, 3-Primary Sha Witnesses & Eisenstein Cubic Paley-Clique Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdCubicTwist3Selmer.lean"
    theorems_verified: 20
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_velu_perturbed_26B_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_noncubic_residue_pair_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_nonsquare_sha3_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_even_k_fails_odd_discriminant_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_birational_431_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_tamagawa_c3_missing_2_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_velu_perturbed_26B_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_noncubic_residue_pair_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_nonsquare_sha3_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_even_k_fails_odd_discriminant_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_birational_431_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_tamagawa_c3_missing_2_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
---

# OMSC01 Cubic-Twist 3-Isogeny Descent, 3-Primary $\mathrm{Sha}$ Witnesses & Eisenstein Cubic Paley-Clique Collider Receipt (`2026-12-01`)

- **Live Zenodo Publication:** DOI `10.5281/zenodo.24709115` — https://zenodo.org/records/24709115 (HTTP `200 OK`, Zenodo-only; supersedes v1.0.1 `24708398`).
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_bsd_cubic_twist_3selmer.om`, `src/omsci_bsd_cubic_twist_3selmer_20core.om`, `src/omsci_bsd_cubic_twist_3selmer_publish.om`) — **zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python, zero CUDA**.
- **Built-In Live-Counted Oracles (`0` mismatches):**
  - Cornacchia $4p = L^2 + 27 M^2$ ($L \equiv 1 \pmod 3$) vs. brute-force Legendre point counting across the first `500` primes $p \ge 5$ × $k \in [1..30]$ ($p \nmid k$): **`14,982 / 14,982` live-counted PASS (`0` mismatches)**.
  - Dokchitser $t$-invariance ($F(1/t) = w(C_k) t^2 F(t)$ at $t = 1.25$) locking exact conductor $N(C_k)$ and root number $w(C_k)$ across all $21$ cubefree $k \in [1..24]$ plus $k = 60$: **`22 / 22` live-counted PASS (`0` mismatches)**.
  - Strong-BSD rank-$0$ Tamagawa oracle across all $k \bmod 9$ residue classes ($k \in \{3, 4, 5, 10, 11, 18, 25, 44\}$) locking $c_3 = 3$ ($k \equiv \pm 1$), $c_3 = 2$ (Kodaira Type $\mathrm{III}^*$, $k \equiv \pm 2$), and $c_3 = 1$ otherwise (plus $u_3 = 3$ for $9 \mid k$): **`8 / 8` live-counted PASS (`0` mismatches)**, plus `86/86` rank-$0$ curves in $3 \le k \le 300$ verified exact perfect-square $|\mathrm{Sha}|_{\mathrm{an}}$.
  - Six Strong-BSD / rank anchors PASS: $k=6$ ($w=-1, s_\phi=2, s_{\hat{\phi}}=0, r_{\mathrm{bnd}}=1$), $k=7$ ($w=-1, 1, 1, 1$), $k=9$ ($w=-1, 1, 1, 1$), $k=19$ ($w=+1, 1, 2, 2$), $k=60$ ($w=+1, 3, 0, 2$, $|\mathrm{Sha}|_{\mathrm{an}} = 9 = 3^2$, Selmer's classic curve), and $k=657$ ($w=-1, 2, 2, 3$).
- **20-Core Grace ARMv9 Deep Sweep (`receipts/bsd_cubic_twist_20core_run.txt`, `362 ms`):**
  - **`41,596`** cubefree cubic twists $2 \le k \le 50,000$ (`w_pos = 20,792`, `w_neg = 20,804`): **`0 / 41,596` parity exceptions** ($w(C_k) = (-1)^{s_\phi + s_{\hat{\phi}} - 1}$).
  - Exact distributions: $r_{\mathrm{bnd}} \in [0..4] = (10099, 18805, 10607, 1999, 86)$; $s_\phi \in [1..5] = (18569, 15726, 6132, 1114, 55)$; $s_{\hat{\phi}} \in [0..3] = (28659, 11080, 1843, 14)$.
  - Bhargava–Shnidman empirical comparison: $\mathbb{E}[3^{s_\phi}] = 11.212$ (`9.204` at $5\text{K} \to 11.212$ at $50\text{K}$; `19.265` for $3\mid k$, `7.633` for $3\nmid k$), while dual $\mathbb{E}[3^{s_{\hat{\phi}}}] = 1.895$ (`1.905` at $5\text{K}$; `1.310` for $3\mid k$, `2.155` for $3\nmid k$).
  - Explicit 3-primary $\mathrm{Sha}$ witnesses (strict integer check $|\mathrm{ratio}-\mathrm{int}|\le 0.02$): **`96`** curves with $|\mathrm{Sha}| = 9$ (first $k=60$; `25` in portable $5\text{K}$) and **`5`** curves with $|\mathrm{Sha}| = 81 = 9^2$ (first $k=8,410 = 2\cdot 5\cdot 29^2$, plus $k=10,580, 12,100, 39,675, 41,772$); `0` with $|\mathrm{Sha}| = 729$ within $k \le 50,000, N \le 2.5\times 10^7$.
- **Improved Eisenstein Cubic Paley-Clique 3-Selmer Tunnels ($p_i \equiv 1 \pmod 9, 3^{(p_i-1)/3} \equiv 1 \pmod{p_i}$, no redundant $2^{(p_i-1)/3}$ restriction):**
  - Portable ($p \le 30\text{K}$, `180` vertices): `165` 4-cliques led by `(271, 919, 24877, 25471)` ($s_\phi=4, s_{\hat{\phi}}=5, r_{\mathrm{bnd}}=8$); `2` 5-cliques led by `(3889, 8929, 16921, 22483, 24337)` ($s_\phi=5, s_{\hat{\phi}}=6, r_{\mathrm{bnd}}=10$).
  - 20-Core ($p \le 150\text{K}$, `750` vertices): `30,262` 4-cliques led by `(73, 2971, 92467, 128341)` ($4, 5, 8$); `1,001` 5-cliques led by `(73, 5113, 46639, 97579, 112339)` ($5, 6, 10$); **`4` 6-cliques** led by **`(12421, 33931, 44623, 79669, 81199, 119503)`** ($s_\phi=6, s_{\hat{\phi}}=7, r_{\mathrm{bnd}}=12$).
- **Lean 4.36.0 Kernel Proof (`proofs/BsdCubicTwist3Selmer.lean`):**
  - **`20/20` theorems PASS** on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, `0` warnings, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`), including universal Vélu 3-isogeny identity, universal birational identity, universal odd-$k$ good-reduction-at-2 theorems for $E_k$ and $E'_k$, universal 3-isogeny exact-sequence rank/$\mathrm{Sha}[3]$ bound & parity law, Cornacchia Eisenstein norm identity, universal Tamagawa $c_3(C_k)$ Kodaira classification, concrete anchor points & 4/5/6-clique witnesses via `powMod`, `41,596`-curve conservation, and `6` broken-model negative controls (`neg_ctrl_*`) refuted.
- **3-Node Bit-Exact `OMSC01` Capsule (`paper/bsd_cubic_twist_3selmer.omp`, `672` bytes):**
  - `SHA-256: fc7d054091d74d21cc1e0bde7c2d0ba854a8e00eb3eeed1b5569cd727cca0a1a`, `omh08_x0=0xf8c7d1c0d317c48c`, `root_digest=0xe7c8933fe8991ce3`.
  - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`); verified by `omsci_core` (`VERI`), `tectonic` (`0` overfull hboxes), and `4/4` runtime negative controls PASS (`rc=61`, `rc=64`, `-26B` Vélu, `(7,13)` non-cubic pair).
- **Honest Mathematical Scope Boundary:**
  - Finite-family 3-isogeny Selmer sweeps and explicit Cubic Paley cliques provide exact rank upper bounds, parity verifications, and Strong-BSD $|\mathrm{Sha}|_{\mathrm{an}}$ witnesses without claiming an analytic proof of BSD or unbounded ranks for all cubic twists.
