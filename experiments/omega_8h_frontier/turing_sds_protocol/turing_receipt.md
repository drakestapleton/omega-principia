# Turing Gain & Active Experiment Selection Receipt — 2026 Open Signed Difference Sets (`TURING-SDS-2026-P1`)

**What this unlocks:** Using only **24 oracle queries** on smaller group orders (`v <= 250`), Omega's Pure Seeded `OM-2` **Active Experiment Selector** (`turing_score split`) automatically discovered a 15-bit, zero-false-positive algebraic obstruction law (`pp_2K_lt_M OR exp_signed_lt_M OR lvl1_any_inv_fail`) that transfers out-of-size to **17,195 sealed unseen `v > 250` Open Signed Difference Sets** with **`+7,016.868128 T_ideal`** (**`+0.408076 T_ideal/obs`**), beating a matched **Random Experiment Chooser** (`+2,709.484519 T_ideal`, `+0.157573 T_ideal/obs`, 1,814 false positives) by **`+4,307.383609 T_ideal`** (**`+0.250502 T_ideal/obs`**, **2.59×** higher held-out compression) while passing every mandatory negative control (`<= 0 T_ideal`) and achieving 100% bit-exact parity across Apple Silicon macOS (Mach-O) and DGX Spark Grace AArch64 (static ELF).

- **Protocol:** `omega-turing-swarm/v1.14` (M. Drake Stapleton, *"Computing Machinery and Understanding: From the Imitation Game to the Turing"*, v1.14, DOI `10.5281/zenodo.23437498`, `https://zenodo.org/records/23437498`)
- **Reporting Kind:** `T_ideal` (idealized log-loss in exact integer micro-bits; `1 bit = 1,000,000 ub`; Q16 Krichevsky–Trofimov add-1/2 smoothing). `T_real` bitstream coding and `T/J` physical energy yield are `NOT_RUN`.
- **Hardware Scope:** Pure CPU AArch64 (`MacBook` Apple Silicon Mach-O + `DGX Spark` Grace Linux AArch64 static ELF). Zero GPU usage; zero proof-lane edits; zero C, `gcc`, floats, or Python in discovery, frozen rules, null shuffler, or scorer.

---

## 1. Step A — Preregistered Profile `P` & Seal Commitment

- **Profile File:** `profile_P.json` (SHA-256 `7d7f08ea56fe5a793de23b0639932e6f79e038858dff32acd6c06610bf644683`, committed `2026-12-08T09:24:45Z` strictly before discovery; `test_query_history = NONE`).
- **Source Corpus:** All `22,325` `"status": "Open"` entries in `experiments/overnight_1pflop_comb/sds_2026.json` (`2d1cbcc49a9db9758592cf2966239d98d9f544aeef3e865cabb0b2a2e1d597ed`), labeled by the exact disjoint union of `3,856` verified nonexistence certificates:
  - Theorem A (`turyn_signed_nonexistence_2026.tsv`, `0defa92a3e65993741cd49e4984a0a67b1f618cc3fe5b7ebfadf1b941a8da964`): `2,075` Open entries.
  - Theorem B (`tower_descent_extra_2026.tsv`, `4aa048036b074f6db664d033ac1498dfe1cf1db1132dd2b46b0830c4191be95e`): `1,781` Open entries (`0` overlap).
- **Out-of-Size Transfer Split (`v <= 250` vs `v > 250`, canonical ascending `(v, k, lam, exp_g, rank_g, key)`):**
  - `D_discover` (`v <= 250`, even index, `n = 2,565`): oracle query pool (`B_q = 24` queries per arm; `data/d_discover_int.txt` SHA-256 `6052e115b5d098a57e1ba07d398f9cf4e6b1b48618d3dd8c82027d8926e2b391`).
  - `D_cal` (`v <= 250`, odd index, `n = 2,565`): frozen Q16 KT add-1/2 calibration pool used only after rule formulas are selected (`data/d_cal_int.txt` SHA-256 `880189ededf56565385ad57c484a9cd976fa85a121554a9c3889c7dc50f331ea`).
  - **`D_sealed`** (`v > 250`, **`n = 17,195`**): blinded unseen transfer set, evaluated **exactly once** in Step D:
    - `data/d_sealed_features.tsv` SHA-256: `ed40050df1567f1c29135096baec1fb75ac7c5539ddb7fbc1dc812bfb6ac9f76`
    - `data/d_sealed_labels.tsv` SHA-256: `5e67fce889b1c566bc6687477aa5571b3625bf5418509e9fc2e2d1b5385533c8`
    - `data/d_sealed_int.txt` SHA-256: `356baef2aa7e5759e881dcd7d070281449daac25f8448b0a2f9b8f5b54335b10`
- **Prefix-Free Grammar `L(M | G)` (Assumption A1):** 16 elementary bounded-op arithmetic predicates `A0..A15` combined into `4,317` canonical rules (`CONST_FALSE` 2b, `ATOM` 6b, `OR2`/`AND2` 11b, `OR3` 15b, `AND2_OR1` 16b, `OR4` 20b; verified exact Kraft sum `173447/262144 = 0.661648 <= 1.0`, noting immutable `profile_P.json` display typo `0.66168212890625` preserved untouched to keep its pre-discovery SHA-256 `7d7f08ea...` intact), plus `32` bits for the two frozen Q16 emission probabilities. Op budget `B_ops = 10,000` primitive integer ops/instance (multi-level Theorem B state-tree search and composite divisor-lattice enumeration forbidden).

---

## 2. Steps B & C — Matched Active vs Random Discovery (`EXP-003`) & Rule Freeze

Both arms ran inside Pure Seeded `OM-2` `sds_discover_om2.om` (SHA-256 `837b501647220c0ae4bbf383150228205b072c955bc6ff9d19e08f8716ee96c1`, `omega-inspector scan --strict --json` `rc=0 CLEAN`) over the exact same `4,317` candidate pool, grammar, op budget, and `B_q = 24` query budget on `D_discover`:

- **Arm A (`Omega Active Experiment Selector`):** Maximized exact micro-bit split entropy `H_2(k_pos / |H_t|)` via `ty_split_ig_ub` (cross-checked **24/24 exact matches** against standalone `turing_score split` CLI). Collapsed the consistent hypothesis frontier `4317 -> 2096 -> 985 -> 502 -> 251 -> 129 -> 64 -> 32 -> 16 -> 8 -> 4 -> 2` in the first 11 queries (`0.997`–`1.000` bit/query) and froze:
  - **`frozen_active_rule_v1.om`** (SHA-256 `e370206181ca01be06fe70a808d543fbbc7ece493f65c322056b91ca47cc59b1`, `rule_id = 714`, `OR3` tag `110`, `L_formula = 15` bits, **`L_M_bits = 47`**):
    `pp_2K_lt_M(A6) OR exp_signed_lt_M(A9) OR lvl1_any_inv_fail(A12)`
  - Discovery `24`-query confusion: `tp=14, fp=0, fn=1, tn=9`. Calibration (`D_cal`, `2,565` rows): **`tp=300, fp=0, fn=116, tn=2149`** -> frozen Q16 KT `q(y=1 | p=1) = 65426/65536`, `q(y=1 | p=0) = 3370/65536`.
- **Arm B (`Random Experiment Chooser`, `xorshift64*` seed `0x5344533230323601`):** Drew `24` distinct queries uniformly without replacement; its frontier remained stalled at `527..519` hypotheses through query 21 and froze:
  - **`frozen_random_rule_v1.om`** (SHA-256 `3926d73b5503fa0bb881413a07a01c1277029af1ad5d948f930680be45ef231a`, `rule_id = 835`, `AND2_OR1` tag `1110`, `L_formula = 16` bits, **`L_M_bits = 48`**):
    `(n_exact_square(A0) AND cyclic_group(A2)) OR pp_2K_lt_M(A6)`
  - Discovery `24`-query confusion: `tp=3, fp=0, fn=3, tn=18`. Calibration (`D_cal`, `2,565` rows): `tp=288, fp=199, fn=128, tn=1950` -> frozen Q16 KT `q(y=1 | p=1) = 38744/65536`, `q(y=1 | p=0) = 4052/65536`.
- **Freeze Manifest:** `frozen_rules_manifest.json` (SHA-256 `4756cdde959043f159ab5d9203de6f285f9253cc5128331aaf0b9309577ecaf5`, committed `2026-12-08T09:32:35Z` before opening `D_sealed`).

---

## 3. Step D — One-Shot Sealed Evaluation on `D_sealed` (`v > 250`, `n = 17,195`)

Scored once via Pure Seeded `OM-2` `turing_score.om` (`SELF_TEST PASS 7/7` on both MacBook and Spark; `sealed_pos = 2,989`, `sealed_neg = 14,206`, `q16_b_y1 = 10638/65536`, `L_D_given_B_ub = 11,470,445,333 ub`, `L_D_given_uniform_ub = 17,195,000,000 ub`):

| Model / Baseline | `L_B` | `L_M` | `L(D\|M)` (`ub`) | `FP` | `FN` | `max_ops` (`/10000`) | `T_ideal_ub` | **`T_ideal`** | **`T_specific` (`T/obs`)** | `T_vs_uniform` | `T_vs_B_size` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Primary Baseline `B`** (Empirical `D_cal`) | 16 | 16 | `11,470,445,333` | 0 | 2,989 | 0 | `0` | `+0.000000` | `+0.000000` | `+5708.554667` | `-52.979323` | `ZERO_GAIN` |
| **Alt Baseline `B_size_parity`** (`v % 2 == 0`) | 16 | 33 | `11,400,466,010` | 6,773 | 1,262 | 1 | `52,979,323` | `+52.979323` | `+0.003081` | `+5761.533990` | `+0.000000` | `POSITIVE_GAIN` |
| **Arm B — `frozen_random_rule_v1`** | 16 | 48 | `8,728,960,814` | **1,814** | 915 | 1,058 | `2,709,484,519` | **`+2709.484519`** | **`+0.157573`** | `+8418.039186` | `+2656.505196` | `POSITIVE_GAIN` |
| **Arm A — `frozen_active_rule_v1`** | 16 | 47 | `4,422,577,205` | **0** | **779** | 2,098 | `7,016,868,128` | **`+7016.868128`** | **`+0.408076`** | **`+12725.422795`** | **`+6963.888805`** | **`POSITIVE_GAIN`** |
| **Head-to-Head (`Active` over `Random`)** | 48 | 47 | `4,422,577,205` | `-1,814` | `-136` | — | `4,307,383,609` | **`+4307.383609`** | **`+0.250502`** | — | — | **ACTIVE WINS (`2.59x`)** |

- **Op-Budget Compliance:** `frozen_active_rule_v1` peaked at `2,098` ops (`total_ops = 4,423,342`, mean `257.2` ops/instance, `budget_violations = 0`); `frozen_random_rule_v1` peaked at `1,058` ops (`total_ops = 1,602,635`, `budget_violations = 0`).
- **Out-of-Size Theorem Breakdown (`frozen_active_rule_v1`):** `0 / 14,206` false positives (`100.00%` precision), `1,520 / 1,598` (`95.12%`) recall on unseen Theorem A kills, and `690 / 1,391` (`49.60%`) recall on unseen Theorem B kills strictly from level-1 (`L = q`) arithmetic checks without any multi-level state-tree search.

---

## 4. Step E — Mandatory Negative Controls & Smallest Counterexamples

### 4.1 Negative Controls (All Must Yield `<= 0 T_ideal`)

| Control | Setup | `L_M` | `FP` | `FN` | `T_ideal_ub` | **`T_ideal`** | **`T_specific`** | Status |
|---|---|---:|---:|---:|---:|---:|---:|---|
| **E.1a — Lemma 2 Memorizer (`24q`)** | Stores 24 discovery pairs (`312b`) + `16b` fallback `B` | 328 | 0 | 2,989 | `-312,000,000` | **`-312.000000`** | `-0.018144` | **PASS (`<= 0`)** |
| **E.1b — Lemma 2 Memorizer (`2565`)** | Stores all `D_discover` labels (`2565b`) + `16b` fallback `B` | 2,581 | 0 | 2,989 | `-2,565,000,000` | **`-2565.000000`** | `-0.149171` | **PASS (`<= 0`)** |
| **E.2a — Shuffled Null (`Active`)** | Frozen Active rule on `xorshift64*` (`0x4e554c4c32303236`) label-permuted `D_sealed` | 47 | 1,834 | 2,613 | `-17,598,201,386` | **`-17598.201386`** | `-1.023448` | **PASS (`<= 0`)** |
| **E.2b — Shuffled Null (`Random`)** | Frozen Random rule on identical shuffled `D_sealed` | 48 | 3,224 | 2,325 | `-3,573,017,231` | **`-3573.017231`** | `-0.207793` | **PASS (`<= 0`)** |
| **E.3 — Invariance & Op Budget** | Group-factor permutation invariance (`4/4` PASS) + `0` budget violations across `17,195` rows | — | — | — | — | — | — | **PASS** |

### 4.2 Preserved Smallest Sealed Counterexamples (`v > 250`)

- **`frozen_active_rule_v1` — Smallest False Positive:** `NONE` (`0 / 14,206` surviving Open entries).
- **`frozen_active_rule_v1` — Smallest False Negative (overall & Theorem B):** `SDS(252,85,4,[2,126])` (`idx=91`, `v=252, k=85, lam=4, exp_g=126`, `ops=228`). Ground truth: Theorem B (`q=3, q^e=9, M=9, fail_L=9`). Survives level-1 Kronecker check `L = 3` and collapses only at level-2 `L = 9`, confirming zero hidden tree search inside `A12`.
- **`frozen_active_rule_v1` — Smallest Theorem A False Negative:** `SDS(255,174,5,[255])` (`idx=249`, `v=255, k=174, lam=5, exp_g=255`). Ground truth: Theorem A (`t=2, w=85=5*17, K=3, M=13, bound=12`). Requires proper intermediate composite divisor `w=85 | 255` outside prime-power `A6` and full-exponent `A9`.
- **`frozen_random_rule_v1` — Smallest False Positive:** `SDS(252,27,2,[252])` (`idx=84`, `v=252, k=27, lam=2, exp_g=252`, `ops=30`, surviving Open `y=0`). `k - lam = 25 = 5^2` (`A0=1`) and cyclic `exp_g = v = 252` (`A2=1`), causing Random's overfitted `(A0 AND A2)` clause to misfire (`1,814` sealed FPs total).
- **`frozen_random_rule_v1` — Smallest False Negative:** `SDS(252,85,4,[2,126])` (`idx=91`, `ops=64`, Theorem B `fail_L=9`).

---

## 5. Pure-OM-2 Audit & Cross-Platform Bit-Exact Parity (MacBook Mach-O vs DGX Spark ELF)

| Artifact / Log | `omega-inspector --strict` | MacBook / Spark SHA-256 (Identical) |
|---|---|---|
| `turing_score.om` | `rc=0 CLEAN` (`max_regs=8`, 0 hazards) | `3710394be2cbaa739f85e087954c781658a58bb30c225295ea187b31df733277` (`SELF_TEST PASS 7/7`) |
| `sds_discover_om2.om` | `rc=0 CLEAN` (`max_regs=15`, 0 hazards) | `837b501647220c0ae4bbf383150228205b072c955bc6ff9d19e08f8716ee96c1` |
| `frozen_active_rule_v1.om` | `rc=0 CLEAN` (`max_regs=10`, `reg_warn=0`) | `e370206181ca01be06fe70a808d543fbbc7ece493f65c322056b91ca47cc59b1` |
| `frozen_random_rule_v1.om` | `rc=0 CLEAN` (`max_regs=10`, `reg_warn=0`) | `3926d73b5503fa0bb881413a07a01c1277029af1ad5d948f930680be45ef231a` |
| `baseline_size_parity_v1.om` | `rc=0 CLEAN` (`max_regs=6`, `reg_warn=0`) | `9dab30da8e7e78699c2d2199d16fed3495bdbd4c6064e2c0a38ca23a53275022` |
| `sds_null_shuffle_om2.om` | `rc=0 CLEAN` (`max_regs=6`, `reg_warn=0`) | `6a80db5fff06944488fedc74abcfb47a1f9589743d51c65085c44e088bbacbb3` |
| `discovery_run_*.log` | Bit-exact match + `24/24` CLI split check | `17e2dd93916a88e6185034774bad37e947d62389c1404c1cfa0a216d4503785d` |
| `sealed_active_eval_*.log` | Bit-exact match (`17,195` rows) | `79025464cd539ad392e5d49544c3e0e33d3e216082a71acc39c94bf3a2a4f356` |
| `sealed_random_eval_*.log` | Bit-exact match (`17,195` rows) | `fd50971359c86a6b689387e9d2e05d0ed17e6cf3071a7ce101847483f6954160` |
| `d_sealed_shuffled_int.txt` | Bit-exact match (`xorshift64*` null world) | `dca9f70b82ae29ea3cf87e5b8ad052da6ad643cabb5ad91024794f04ca466bb1` |
| `turing_scores_*.log` | Bit-exact match (all 11 score blocks) | `f5ba72dae3ebb87ec1785d79237e3566fbc0b527595c0fd04d9da81a5b7e3189` |
