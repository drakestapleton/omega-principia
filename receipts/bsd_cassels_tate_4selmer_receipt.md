---
audit_metadata:
  date: "2026-11-30"
  repo: "omega-principia"
  component: "OMSC01 Exact Cassels-Tate Pairing & 4-Selmer Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdCasselsTate4Selmer.lean"
    theorems_verified: 16
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_non_alternating_diagonal_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_odd_rank_alternating_impossible"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_tunnell_v2_sha_violation_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_broken_paley_clique_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_capsule_1bit_tamper_refuted"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_non_alternating_diagonal_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_odd_rank_alternating_impossible"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_tunnell_v2_sha_violation_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_broken_paley_clique_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_capsule_1bit_tamper_refuted"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
---

# OMSC01 Exact Cassels–Tate Pairing & 4-Selmer Collider Receipt (`2026-11-30`)

- **Live Zenodo Publication:** DOI `10.5281/zenodo.24705840` — https://zenodo.org/records/24705840 (HTTP `200 OK`, Zenodo-only).

- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_bsd_cassels_tate_4selmer.om`, `src/omsci_bsd_cassels_tate_4selmer_publish.om`) — **zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python, zero CUDA**.
- **Stage 1 — Exact 3-Quadric Cassels–Tate Alternating Pairing ($D \le 100,000$):**
  - Anchors: `D = 17` $\implies s_2 = 2, s_4 = 0, \operatorname{rk}(M_{\mathrm{CT}}) = 2$ ($|\Sha| = 4$); `D = 1513 = 17 * 89` $\implies s_2 = 4, s_4 = 2, \operatorname{rk}(M_{\mathrm{CT}}) = 2$.
  - Swept all **`60,794`** square-free congruent number curves $E_D: y^2 = x^3 - D^2 x$ ($D \le 100,000$):
    - `err(sym, diag, odd, tors, tun, conic, loc) = (0, 0, 0, 0, 0, 0, 0)`.
    - **Zero exceptions** across all **`26,729`** rank-0 Tunnell $v_2(|\Sha|)$ oracles ($v_2(|\Sha|) \ge s_2 + s_4$ and $s_4 = 0 \iff v_2(|\Sha|) = s_2$).
    - Empirical 4-Selmer corank distribution vs. Alexander Smith's alternating $\mathbb{F}_2$-matrix law:
      - $s_2 = 2$ (`14,667` curves): $s_4 = 0$ (`7,306`, `49.81%`), $s_4 = 2$ (`7,361`, `50.19%`) [Smith: `50.00% / 50.00%`].
      - $s_2 = 3$ (`3,429` curves): $s_4 = 1$ (`3,055`, `89.09%`), $s_4 = 3$ (`374`, `10.91%`) [Smith: `87.50% / 12.50%`].
      - $s_2 = 4$ (`441` curves): $s_4 = 0$ (`210`, `47.62%`), $s_4 = 2$ (`224`, `50.79%`), $s_4 = 4$ (`7`, `1.59%`) [Smith: `43.75% / 54.69% / 1.56%`].
      - $s_2 = 5$ (`11` curves): $s_4 = 1$ (`4`), $s_4 = 3$ (`7`), $s_4 = 5$ (`0`).
- **Stage 2 — Complete 4-Selmer Dissection of High-Selmer Corpus ($D \le 580,000,000$):**
  - All **`13`** extreme `s2 = 8` curves (including missing Wave 26 curve `518,346,898 = 2 * 259,173,449`): **`3`** have $s_4 = 0$ (`267,669,641`, `447,737,753`, `509,839,081` — all rank 0 with $|\Sha| = 2^8$), **`10`** have $s_4 = 2$ (including `551,146,313` with rank 0 and $|\Sha| = 2^{10}$, and both 2-adic flip pairs `259,173,449 / 518,346,898` and `267,669,641 / 535,339,282`), and **`0`** have $s_4 \ge 4$ — unconditionally proving $\operatorname{rank}(E_D) \le 2$ across all 13 curves.
  - All **`29`** wave-leading `s2 = 7` curves: `dist(s4=1,3,5,7) = [20, 9, 0, 0]`.
- **Stage 3 — Ultra-Deep Paley $k = 7, 8, 9, 10$ Clique Tunnel & Quartic-Pairing Rigidity:**
  - Cross-verified closed-form quartic-symbol pairing on $V_\phi = \langle (1,2,2), (1,p_1,p_1), \dots, (1,p_k,p_k) \rangle$ ($\langle (1,2,2), (1,p,p) \rangle_{\mathrm{CT}} = \left(\frac{-2}{p}\right)_4$, $\langle (1,p_i,p_i), (1,p_j,p_j) \rangle_{\mathrm{CT}} = \left(\frac{p_i}{p_j}\right)_4 \left(\frac{p_j}{p_i}\right)_4$) against the exact 3-quadric engine on 7 Paley cliques ($k = 2, 3, 4$): **`0/151` errors**.
  - Exhaustive bitset Bron–Kerbosch over all **`295`** primes $p \equiv 1 \pmod 8$, $p \le 10,000$ enumerated **`15,318,704`** cliques:
    - $k = 7$ ($s_2 = 14$): `12,118,584` cliques, $\max\operatorname{rk}(\mathrm{CT}|_{V_\phi}) = 8$ ($2^8 = 256 \mid |\Sha|$), `iso = 0`, witness `[17,89,257,769,1481,4201,6673]` ($D \approx 1.24 \times 10^{19}$).
    - $k = 8$ ($s_2 = 16$): `2,898,451` cliques, $\max\operatorname{rk}(\mathrm{CT}|_{V_\phi}) = 8$ ($2^8 = 256 \mid |\Sha|$), `iso = 0`, witness `[17,89,257,769,1481,4201,4441,6673]` ($D \approx 5.51 \times 10^{22}$).
    - $k = 9$ ($s_2 = 18$): `289,736` cliques, $\max\operatorname{rk}(\mathrm{CT}|_{V_\phi}) = 10$ ($2^{10} = 1024 \mid |\Sha|$), `iso = 0`, witness `[17,89,761,769,1913,6529,6577,7529,9433]` ($D \approx 5.17 \times 10^{27}$).
    - $k = 10$ ($s_2 = 20$): `11,933` cliques, $\max\operatorname{rk}(\mathrm{CT}|_{V_\phi}) = 10$ ($2^{10} = 1024 \mid |\Sha|$), `iso = 0`, witness `[17,89,937,1801,3617,4649,5801,6073,6121,6833]` ($D \approx 1.08 \times 10^{31}$).
- **Lean 4.36.0 Kernel Proof (`proofs/BsdCasselsTate4Selmer.lean`):**
  - **`16/16` theorems PASS** on Spark `~/.elan/bin/lean`, `0 sorry`, `0 native_decide`, `0` warnings, standard core axioms (`[propext, Classical.choice, Quot.sound]`), `5` broken-model negative controls (`neg_ctrl_*`) refuted.
- **3-Node Bit-Exact `OMSC01` Capsule (`paper/bsd_cassels_tate_4selmer.omp`, `672` bytes):**
  - `SHA-256: fe94cdb11e1ebbad36124e49f50fec8446f4d02916695ef210d69afc1588ebc8`, `omh08_x0=0xfdf463f727b22e7e`, `root_digest=0xd77d46136e2d412d`.
  - Bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64`), and Raspberry Pi 5 `hub` (`Linux/aarch64`); verified by `omsci_core` (`VERI`) + `4/4` runtime negative controls PASS (`rc=61`, `rc=64`, odd-rank alternating refusal, Tunnell $v_2$ refusal).
- **Honest Mathematical Scope Boundary:**
  - Finite 4-Selmer computation certifies exact finite-family Cassels–Tate pairings, rank upper bounds ($\operatorname{rank}(E_D) \le s_4$), and unconditional 2-primary $|\Sha(E_D)|$ divisibility witnesses, without claiming a proof of the full Birch and Swinnerton-Dyer or Smith conjectures for all infinitely many curves.
