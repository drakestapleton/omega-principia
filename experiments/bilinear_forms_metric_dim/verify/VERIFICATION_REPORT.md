# Independent Adversarial Verification Report: Metric Dimension of $H_2(2,2)$ and $H_2(3,3)$

**Verifier:** `@verifier` (zero shared code with `upper/`, `lower/`, or `lit/`)  
**Scope:** Independent pure seeded Omega (`OM-2`) verification across Apple Silicon macOS & DGX Spark Linux AArch64 + standalone zero-Mathlib Lean 4.36.0 formalization + line-by-line audit of symmetry reduction, B&B pruning soundness, impossibility certificates, and literature bounds.

---

## Executive Summary & Final Plain-Language Verdict

> **Plain-language conclusion:** For $2\times 2$ binary matrices under rank-of-XOR distance, we independently verified and formally proved in Lean 4 that the exact minimum number of landmarks is **4** (all 560 3-landmark choices fail, and 144 4-landmark choices work). For $3\times 3$ binary matrices, we independently verified that **9 landmarks are provably impossible** (across all 515 canonical symmetry orbits) and **11 landmarks provably work** (all 512 matrices receive unique signatures, formally kernel-checked in Lean 4), cutting the previously published open interval of **[7, 32]** down to just **{10, 11}**—leaving **10** as the sole remaining open integer.

| Graph | Published Literature Bounds | Independently Verified Bounds | Exact Status | Lean 4.36.0 Formalized |
|---|---:|---:|---|---|
| $H_2(2,2)$ ($16$ matrices) | Exact **$4$** (Cáceres et al. 2007; Bailey & Cameron 2011; Bailey 2015) | **Exact $4$** ($0/560$ at $k=3$; $144/1820$ at $k=4$) | **SOLVED & VERIFIED** | Exact $= 4$ (`H222_upper_le_4`, `H222_lower_gt_3`, `H222_no_3_resolving`) |
| $H_2(3,3)$ ($512$ matrices) | **$[7, 32]$** (Lower $\ge 7$: Vazquez 2026; Upper $\le 32$: Guo, Li & Wang 2014) | **$[10, 11]$** ($\le 9$ proved impossible; $k = 11$ verified) | **NARROWED TO $\{10, 11\}$** ($m=10$ `rmin=3` impossible; `rmin in {1,2}` `UNRESOLVED / NOT_RUN`) | $\mu \ge 8$ (`H233_lower_ge_8`, zero-search) + $\mu \le 11$ (`H233_upper_le_11`) + pruning & $\mathrm{Aut}$ invariance |

---

## 1. Independent Pure Seeded OM-2 Verifier (`independent_checker.om`)

- **Source:** [independent_checker.om](independent_checker.om) (zero shared code with `upper/` or `lower/`; zero C/gcc/Python/Wolfram).
- **Static Audit (`omega-inspector scan --strict --json`):**
  - MacBook & DGX Spark: **`rc=0 CLEAN`** (`functions=61, edges=89, max_regs=14, reg_over=0, param_over6=0, decl_after_fn=0, nested_new=0, long_ident=0, eager_bounds=0, unbounded_while=0, witt_xor_guard=0, call_cycles=0, zeon_retry_trap=0`).
  - All 10/10 `.om` files across the entire study (`upper/` 6 files, `lower/` 3 files, `verify/` 1 file) independently audited and verified `rc=0 CLEAN`.
- **Cross-Platform Bit-Exact Parity (MacBook Apple Silicon Mach-O == DGX Spark Linux AArch64 ELF):**
  - MacBook stdout SHA-256: `aa8ca5de618fc5e0ed0945ddf6e82422bbf1760fbd740faefcbfaf2c47634ffb`
  - Spark stdout SHA-256:   `aa8ca5de618fc5e0ed0945ddf6e82422bbf1760fbd740faefcbfaf2c47634ffb`
  - **Result:** `BIT-IDENTICAL`.
- **Dual Raw-Bit Rank Cross-Check:** Recomputed $\mathrm{rank}_{\mathbb{F}_2}(M)$ directly from raw row-major bits by two independent algorithms (Gaussian row-echelon elimination and linear row-span cardinality $2^{\mathrm{rank}}$):
  - $2\times 2$ (`0..15`): `gauss==span_ok=1`, exact histogram `[1, 9, 6]`.
  - $3\times 3$ (`0..511`): `gauss==span_ok=1`, exact histogram `[1, 49, 294, 168]`.
  - $\mathrm{Aut}(H_2(3,3))$ verification: $|\mathrm{GL}_3(\mathbb{F}_2)| = 168$, `left_ok=1` ($168 \times 512$ pairs), `right_ok=1` ($512 \times 168$ pairs), `trans_ok=1` ($512$ matrices), `shift_ok=1` ($512 \times 512$ pairs).

---

## 2. Independent Verification of Part 1 ($H_2(2,2)$) & Part 2 ($H_2(3,3)$ Upper Bound)

### 2.1 $H_2(2,2)$ Verification
- Exhaustive $\binom{16}{3} = 560$ three-landmark check: **`total=560 resolving=0`** (`PASS`).
- Exhaustive $\binom{16}{4} = 1{,}820$ four-landmark check: **`total=1820 resolving=144`** (`PASS`).
- `@upper-bound` witness `[0, 1, 8, 11]`: **`distinct=16`** (`PASS`).
- Decoded hand-checkable 3-landmark collision (`L = [0, 1, 2]`): `A = 4` (`[0 0 / 1 0]`) and `B = 5` (`[1 0 / 1 0]`) both produce exact signature **`[1, 1, 2]`** (`equal=1`, `PASS`).

### 2.2 $H_2(3,3)$ Upper-Bound Witness Verification ($k = 11$)
- **Primary `@upper-bound` witness `[0, 84, 1, 98, 58, 297, 366, 449, 358, 328, 9]`:**
  - `CHECK_3X3_SET: k=11 distinct=512 colliding_pairs=0 VERDICT=PASS_RESOLVING` (MacBook == Spark bit-identical).
  - Every landmark ID matches its printed $3\times 3$ row-major matrix in `upper/best_upper.md` bit-for-bit:
    `L[0]=0 [000/000/000]`, `L[1]=84 [001/010/100]`, `L[2]=1 [100/000/000]`, `L[3]=98 [010/001/100]`, `L[4]=58 [010/111/000]`, `L[5]=297 [100/101/001]`, `L[6]=366 [011/101/101]`, `L[7]=449 [100/000/111]`, `L[8]=358 [011/001/101]`, `L[9]=328 [000/100/101]`, `L[10]=9 [100/100/000]`.
- **Secondary verified $k = 11$ witness (discovered by our $m = 11$ negative control of `exact_lower_h233`):**
  - `[0, 1, 2, 32, 43, 53, 256, 449, 333, 84, 102]` -> `CHECK_3X3_SET: k=11 distinct=512 colliding_pairs=0 VERDICT=PASS_RESOLVING`.
- **Broken / near-miss $k = 10$ control `[0, 17, 248, 508, 39, 383, 422, 367, 464, 326]`:**
  - `CHECK_3X3_SET: k=10 distinct=510 colliding_pairs=2 first_collision=(176, 328) VERDICT=FAIL_COLLISION` (exact match with `@upper-bound`'s reported collisions `(176, 328)` and `(353, 399)`).

---

## 3. Independent Verification of Part 3 ($H_2(3,3)$ Lower Bound $\mu \ge 10$, Symmetry Reduction & Soundness Controls)

### 3.1 Symmetry-Reduction & Orbit Audit
- **Ordered $(0, L_1, L_2)$ orbits (`@lit-theory` Table 3.3):** Independently recomputed all $8 + 17 + 12 = 37$ orbits under $\mathrm{Stab}(0, L_1)$ (`|Stab| = 1152, 192, 336` for $L_1 \in \{1, 17, 273\}$); 37/37 min-ID reps, orbit sizes, and rank pairs matched identically (Mac==Spark SHA-256 `becfb58955d3f5aa3adc6e965102d94f73ae8a04bd815a6bc9ff02cf5d38d24d`).
- **Canonical Depth-4 orbits (`@lower-bound` `rmin` $\to$ $\mathrm{Stab}_G(\{0, L_1\})$ $\to$ $\mathrm{Stab}(L_2)$):**
  - Zero-shared-code `independent_checker.om` independently generated all **515 Depth-4 canonical orbits** (`rmin3=6`, `rmin2=343`, `rmin1=166`).
  - Line-by-line diff against BOTH `lower/m8_cert.txt` and `lower/m9_cert.txt`: **515/515 `(idx, L0, L1, L2, L3, rmin, avail)` records matched with 0 discrepancies!**
  - Soundness proof verified: for any resolving set $S$ with minimum pairwise rank $r_{\min}$, mapping an attaining pair to $(0, C_{r_{\min}})$, selecting the minimum $\mathrm{Stab}_G(\{0, C_{r_{\min}}\})$-orbit element as $L_2$, and then the minimum $\mathrm{Stab}_{H_2}(L_2)$-orbit element as $L_3$ preserves $r_{\min}$ and forces every remaining landmark of $S$ into `avail`.

### 3.2 Line-by-Line Pruning Soundness & Certificate Audit
- Audited every line of `lower/exact_lower_h233.om` (Rules P1 3-ary pigeonhole, P2 union $B_1$ + 2-hit bonus, P3 single-cell $C_{\max}$, P4 `Not-2`, `solve_r1`, and sorted descending tail-sum cutoff Rule B):
  - Verified mathematically (and formally proved the P2/P3 2-hit bonus & slack inequalities in Lean 4: `pruning_b1_2hit_cell_sound`, `pruning_b1_union_slack_sound`).
  - Verified array capacities and scratch separation (`bkt_cnt`/`bkt_off` size 256 vs max `hit_n2_buf` $= 218 \le 220$; `tmp_cnt[1023]` strictly disjoint from `eval_*` range `0..507` and reset before `refine_part`; `nsc <= 256`).
- **Certificate completeness & cross-host parity:**
  - `lower/m8_cert.txt`: SHA-256 `878156b22e926394342c3702ab180f450d0ca1536a49036c6ce50a8ce460b887` (Mac==Spark), `515/515` orbits `idx=0..514`, `0` missing, `0` non-`IMPOSSIBLE`, exact sum of per-orbit nodes = `1,940`.
  - `lower/m9_cert.txt`: SHA-256 `2d5846ce9cef83d7a13add072ddfe7a71dbd24885d8a7d866804fdbf2f6a8973` (Mac==Spark), `515/515` orbits `idx=0..514`, `0` missing, `0` non-`IMPOSSIBLE`, exact sum of per-orbit nodes = `42,501,567`.
- **Independent zero-shared-code `m = 8` proof inside `independent_checker.om`:**
  - Using ONLY elementary 3-ary pigeonhole + 1-hit $B_1$ union bound: `INDEP_M8_PROOF: orbits=515 nodes=23684 found=0 VERDICT=IMPOSSIBLE_PROVED` (Mac==Spark).
- **Independent Spark replay of un-picked `m = 9` shard `7/16`:**
  - Re-executed `exact_lower_h233 9 7 16 1` on Spark (`32` orbits, `3,284,209` nodes, SHA-256 `7b626f94c95af1cb80c57ee2f43f9afaa7f2bbf32002f92c7f7291de87224adc`): **`32/32` `CERT_ORBIT` lines bit-identical to `lower/m9_cert.txt`**.

### 3.3 Negative Controls at Size `k = 11` (Proving Zero False Prunes)
1. **Unmodified `exact_lower_h233` solver run at `m = 11` on orbit `idx = 357` `(0, 1, 2, 32)` on Spark:**
   - Command: `/tmp/ver_exact_lower 11 357 515 1`
   - Output: `FOUND_RESOLVING_SET m=11 landmarks: 0 1 2 32 43 53 256 449 333 84 102 verify_collisions=0` (`nodes=80036`, `pruned_3ary=1420098`, `pruned_B1_union=1664`, `pruned_B1_cell=3844`, `status=FOUND`).
   - Independently confirmed `512/512` distinct signatures (`0` collisions) by `independent_checker.om`.
2. **Independent B&B solver inside `independent_checker.om` run at `k = 11` (searching 4 remaining landmarks freely over all 505 candidates):**
   - Output: `NEG_CTRL_BB_SIZE11: found=1 nodes=39 verified_coll=0 VERDICT=PASS_NO_FALSE_PRUNE` (Mac==Spark).

---

## 4. Standalone Zero-Mathlib Lean 4.36.0 Formal Proof (`proofs/BilinearFormsH233MetricDim.lean`)

- **File:** [BilinearFormsH233MetricDim.lean](../../../proofs/BilinearFormsH233MetricDim.lean)
- **Verification on DGX Spark (`~/.elan/bin/lean`, Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):**
  - **Exit code:** `0` (`0` errors, `0` warnings).
  - **Audit compliance:** 0 sorry, 0 native_decide, axioms: [propext, Classical.choice, Quot.sound], broken_model_controls: 4/4 (4/4 broken-model negative controls refuted via `neg_ctrl_*` theorems).
- **Kernel-checked theorems (19 `#print axioms` receipts):**
  1. `rank2_eq_log2_rowSpanCard2`, `rank3_eq_log2_rowSpanCard3` — Gaussian rank equals $\log_2|\mathrm{rowSpan}|$ for all 16 and 512 matrices (`rank2_distribution`, `rank3_distribution`, `aut_H233_order` $= 28{,}901{,}376$).
  2. `H222_upper_le_4`, `H222_lower_gt_3`, `H222_no_3_resolving`, `H222_concrete_3landmark_collision` — exact $\mu(H_2(2,2)) = 4$ (witness `[0, 1, 8, 11]`, exhaustive 560-subset impossibility, collision `(4, 5)` on `[0, 1, 2]`).
  3. `H233_upper_le_11` — formal proof that `[0, 84, 1, 98, 58, 297, 366, 449, 358, 328, 9]` resolves all 512 vertices of $H_2(3,3)$ (kernel-verified $O(N \log N)$ structural merge-sort + strict-ascent `Nodup` proof; axioms `[propext, Quot.sound]`).
  4. `H233_nearmiss10_collisions` — verifies exact collisions `(176, 328)` and `(353, 399)` of `@upper-bound`'s $k = 10$ near-miss.
  5. `H233_lower_ge_8` — unconditional zero-search formal proof that NO 7-landmark set resolves $H_2(3,3)$ (via exact $|B_1(L)| = 50$, union bound $7 \times 50 = 350$, $512 - 350 = 162 > 2^7 = 128$ pigeonhole), beating the published Vazquez 2026 lower bound ($\ge 7$) inside Lean 4!
  6. `pruning_b1_2hit_cell_sound`, `pruning_b1_union_slack_sound` — formal algebraic soundness of the 2-hit $B_1$ B&B pruning inequalities.
  7. `matDist_translation_invariant`, `matDist_left_gl3_invariant`, `matDist_right_gl3_invariant`, `matDist_transpose_invariant` — complete algebraic invariance of $\mathrm{rank}_{\mathbb{F}_2}(A \oplus L)$ under all generators of $\mathrm{Aut}(H_2(3,3))$.
  8. **4 Broken-Model Negative Controls:**
     - `neg_ctrl_raw_xor_1_suffices_2x2` (raw XOR replaces $\mathbb{F}_2$-rank $\implies$ 1 landmark suffices on $2\times 2$),
     - `neg_ctrl_only_from_zero_admits_3_2x2` (checking only distances from $0$ admits colliding 3-set `[0, 1, 2]`),
     - `neg_ctrl_singular_left_mul_breaks_rank` (singular $P = E_{00}$ fails to preserve $\mathrm{rank}_{\mathbb{F}_2}$),
     - `neg_ctrl_and_breaks_translation_invariance` (bitwise AND breaks XOR translation invariance).

---

## 5. Exact Reproduction Commands

### MacBook (Apple Silicon)
```sh
~/.local/bin/omega-inspector scan experiments/bilinear_forms_metric_dim/verify/independent_checker.om --strict --json
{ printf 'target a64macos\n'; cat experiments/bilinear_forms_metric_dim/verify/independent_checker.om; } | ~/.local/bin/omc > /tmp/independent_checker && chmod +x /tmp/independent_checker && codesign -s - -f /tmp/independent_checker
/tmp/independent_checker | tee /tmp/indep_mac.out && shasum -a 256 /tmp/indep_mac.out
# Expected SHA-256: aa8ca5de618fc5e0ed0945ddf6e82422bbf1760fbd740faefcbfaf2c47634ffb
```

### DGX Spark (Linux AArch64 + Lean 4.36.0)
```sh
~/.local/bin/omega-inspector scan ~/workspace/omega-principia/experiments/bilinear_forms_metric_dim/verify/independent_checker.om --strict --json
~/canon/omega-mv/seed/out/omc < ~/workspace/omega-principia/experiments/bilinear_forms_metric_dim/verify/independent_checker.om > /tmp/independent_checker && chmod +x /tmp/independent_checker
/tmp/independent_checker | tee /tmp/indep_spark.out && sha256sum /tmp/indep_spark.out
# Expected SHA-256: aa8ca5de618fc5e0ed0945ddf6e82422bbf1760fbd740faefcbfaf2c47634ffb

~/.elan/bin/lean ~/workspace/omega-principia/proofs/BilinearFormsH233MetricDim.lean
```
