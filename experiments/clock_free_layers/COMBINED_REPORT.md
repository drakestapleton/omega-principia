# Spark Handoff Combined Report — From Clock-Free Observations to Predictive Compression (Layers 1–10)

> **What this unlocks:** Starting from raw state snapshots with **zero wall-clock timestamps, zero cycle counters, and zero source code**, autonomous pure-Omega inference droids sequentially reconstruct local transition laws, causal happens-before partial orders, internal relative duration scales, transitive clock conversions, bounded clock offsets, hidden network topologies, effective spatial dimension, disturbance horizons, live map interventions, and a **36-byte (`288`-bit) generative model** that predicts `129,024` unseen multi-node trace bits with **`0` errors (`31.38×` lossless compression vs. raw payload, `32.30×` vs. `raw_trace`, beating `gzip -9` by `32.38×`)**—all implemented in **100% pure seeded Omega (`OM-2` + `OSC IR v1 -> sm_121 SASS`)** with **zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, and zero Python**, executed live on **DGX Spark Blackwell GB10 (`sm_121`)** and **Grace ARM64**.

**The everyday analogy:** Imagine watching a sealed mechanical planetarium through a pinhole without a wristwatch. First you figure out which gear teeth mesh (Layer 1) and which levers must trip before others (Layer 2); then you measure one pendulum by counting swings of another (Layers 3–4), bound their phase difference with light-echo pings (Layer 5), chart the unseen hallways from echo counts (Layer 6), deduce whether the hallways form a line, a square floor, a 3D cube, or a branching tree (Layer 7), watch a single tap ripple through the building (Layer 8), catch a secretly jammed door with one targeted knock (Layer 9), and finally fold the entire blueprint into a 36-byte pocket recipe that predicts future runs bit-for-bit (Layer 10).

---

## Executive Verdict Matrix (10/10 Layers Verified)

All 10 layers were executed **strictly in order (`1 -> 10`)** with **genuine physical and conversational epistemic separation**:
- **Scoring Droid (`scoring-droid`):** Operated exclusively on `spark-b87b` inside `~/workspace/clock-free-layers-20261129/scorer_private/` (`chmod 700`), drawing a fresh hardware-random master seed (`0x4cd8005b8ff55ee1`) via `.om` `random` so not even the plan or coordinator knew the hidden rules, offsets, graphs, topology permutations, filter node, or Layer 9 interventions before freezing.
- **Blind Inference Droids (`inference-droid`):** Operated strictly locally on MacBook (`~/.local/bin/omc` `target a64macos`) with zero SSH access, reading only `public_obs/layer_XX/`, sealing every prediction file `chmod 444` and recording its SHA-256 in [`frozen/FREEZE_LEDGER.tsv`](frozen/FREEZE_LEDGER.tsv) (`21/21` seals verified) **before** scoring. A separate fresh isolated Inference Droid ran Layer 1 Step 4 on `dataset_B_shuffled.tsv` alone.
- **Unsealing:** `scorer_private/` was unsealed into [`harness_unsealed/`](harness_unsealed/) (`53` pure-`.om` sources, seeds, and truth tables) **only after** Layer 10 scoring completed.

| Layer | Experiment | Platform / Hardware Scope | Frozen Seal (`SHA-256` prefix) | Headline Held-Out Result | Verdict |
|---:|---|---|---|---|---|
| **1** | Which state can come next? | Physical Spark GB10 `sm_121` (`vfio-pci`, `0 nvidia*`, `XID_DELTA=0`, `fault=0x0`) | `1b14b29f4729`, `f44d745f0f0e` | `f_A` & `f_B`: **`12/12`** 1-step (`10/10` unseen), **`12/12`** 10-step; `f_B_inv`: `0/12` 1-step (`2/120`); `no_change`: `0/12`; `memorized`: `2/12` (`0/10` unseen) | **`VERIFIED`** (`MICROKERNEL_SASS_PASS`, `XID_DELTA=0`) |
| **2** | Which events must precede which others? | Spark Grace ARM64 (exact legal-schedule enumeration) | `21bb0aa39ff0`, `4d30adc045b6` | Phase 1: **`279/279`** (`0` invented, `0` missed); Step 5B restored IDs: **`28/28`** (`0` errors); cycle control flagged `15/15` | **`VERIFIED`** (`EXACT_PARTIAL_ORDER_PASS`) |
| **3** | Can one process measure another? | Live Spark Grace cores 2 & 3 (`memfd` + `cpuset`, zero clock calls) | `6b5b9cb004e6` | Nominal 3A (`21.5×` span): **`0.622%`** med rel err vs **`42.221%`** fixed baseline (`67.9×` better); 3B workload shift breaks by `+215.35%` | **`VERIFIED`** (`LIVE_DUAL_CORE_PASS`) |
| **4** | Do several internal clocks agree? | Live Spark Grace cores 2, 3, 4 (separate `AB` / `BC` runs + core-3 contender) | `49dc3a36bba6` | Clean: **`11/12`** pass 3σ tol (`6/6` long at `0.063%`); B-contended: **`12/12`** end-to-end `A→C` cancels (`0.070%`) while pairwise `B/A` (`79.96%`) & `C/B` (`398.84%`) break | **`VERIFIED`** (`LIVE_3CORE_TRANSITIVITY_PASS`) |
| **5** | Synchronize clocks using exchanged signals | Spark Grace ARM64 (asymmetric delays, quantization, drift, jump control) | `38c08f166f16` | 5A: **`4/4`** covered (vs `56.5`-tick mean symmetric error); 5B: `0/2` naive → **`2/2`** widened; 5C: jump at `exch_id=10` caught blind | **`VERIFIED`** (`BOUNDED_OFFSET_PASS`) |
| **6** | Recover a map from signals | Spark Grace ARM64 (14-node logical network, unit & jittered weighted RTT) | `75ec842ce1d2`, `97e2cd96655b` | `M_6A1`: **`1.0000`** P / **`1.0000`** R / **`18/18`** held-out; `M_6A2_min`: `1.0000` P / `0.9500` R; `M_6B_min` & `M_6B_alt`: both **`15/15`** (`100%`) held-out | **`VERIFIED`** (`NETWORK_GEOMETRY_PASS`) |
| **7** | Infer dimension from neighborhood growth | Spark Grace ARM64 (5 blinded topologies, `N = 48 .. 42,875`) | `d28fb28534b9`, `77834476cb97` | **`5/5 EXACT`** (`1D`, `2D`, `3D`, `Cayley tree`, `4×12 strip`); `~1%` probe drops shift 2D/3D slopes by only `+0.0145` / `-0.0096` vs true maps | **`VERIFIED`** (`INTRINSIC_DIM_5OF5_PASS`) |
| **8** | Predict how a disturbance travels | Spark Grace ARM64 (twin-copy 1-hop/round relay + filter intervention) | `e5a84f287f95` | `M_6A1`: **`56/56`** 8A, **`16/16`** 8B, **`14/14`** 8C, **`42/42`** 8D (`u_filt=N07` exact); breaks 6B tie (`M_6B_min` `53/56`, `M_6B_alt` `21/56`) | **`VERIFIED`** (`INFLUENCE_HORIZON_PASS`) |
| **9** | Detect a change in the map | Spark Grace ARM64 (8 blinded trials, `RTT_WINDOW=10` censoring + probe) | `b131266a5f84`, `398b5b841958`, `0c9f03ec57c1` | **`0/3`** false alarms, **`8/8`** edge localization, **`8/8`** conditions after minimal probe (`HOP_RELAY N00 N03 1`), **`96/96`** untouched RTTs | **`VERIFIED`** (`INTERVENTION_CENSORING_PASS`) |
| **10** | Compress history & predict a new run | Spark Grace ARM64 (14-node coupled system, `16×64×14×9 = 129,024` bits) | `31925cfa2da3`, `9a05488b881a`, `a8e8cc26b0e0` | `mdl_generative_fA` (`288 b` model): **`0/129,024`** bit errors, **`4,112 b` (`31.38×`)**, `0` recon errors vs `gzip -9` (`133,160 b`); random control incompressible | **`VERIFIED`** (`PREDICTIVE_COMPRESSION_31X_PASS`) |

---

## Layer-by-Layer Evidence & Verdicts

### Layer 1 — Which state can come next?
- **Observable:** Committed 9-bit snapshots `(r0, r1, m)` with `r0, r1 ∈ 0..15` (`u4`, `mod 16`) and `m ∈ 0..1` (`u1`) across 8 training runs (`146` rows, `5` complete closed cycles). Dataset A (`public_obs/layer_01/dataset_A_ordered.tsv`) retains intra-run sequence order; Dataset B (`dataset_B_shuffled.tsv`) shuffles snapshots independently per run with sequence labels removed. Held-out starts (`heldout_starts.tsv`) reveal `t=0` only (`10` unseen starts, `2` seen starts). Excluded: timestamps, cycle counters, durations, step indices, and update source code.
- **Supplied by Harness:** Local sequence order inside single GPU thread `tid=0` (for A only), run boundaries, and the declared reversible family $\mathcal{F}$ (`4,718,592` bijections closed under inversion: `(sw0, a0, x0, sw1, a1, x1, gid, ord)`). Executed live on physical Spark Blackwell GB10 (`sm_121`) via `irsm121` + `/tmp/omega_vfio_kern.shm` (`spark-window=20261129T214128Z-09864d`, `PID 125311` untouched, `56` launches, `bwhz=0 hazards`, `263/263` host-matched steps, mutant negative control diverged on `3/8` transitions, `XID_DELTA=0`, `fault=0x0`; see [`receipts/gb10_layer01_receipt.md`](receipts/gb10_layer01_receipt.md)).
- **Frozen Predictions (`layer_01_A_pred.tsv` `1b14b29f4729`, `layer_01_B_pred.tsv` `f44d745f0f0e`):**
  - Droid A (`infer_l01_a.om`) uniquely identified **`f_A = (0, 10, 15, 0, 5, 9, 2, 0)`** (`1 / 4,718,592` matching rules):
    - `m=0`: `u0 = (r0 + 10) mod 16`, `u1 = r1 xor 15`, `m' = 0 xor ((u0&1) xor (u1&1))`
    - `m=1`: `u0 = (r0 + 5) mod 16`, `u1 = r1 xor 9`, `m' = 1 xor ((u0&1) xor (u1&1))`
  - Fresh isolated Droid B (`infer_l01_b.om`) on shuffled B alone found **exact inverse pair** `{f_B = (0,10,15,0,5,9,2,0), f_B_inv = (0,6,15,0,11,9,2,1)}` differing on `512/512` states while inducing the exact same `16` unordered orbits (`8×16 + 8×48`).
- **Held-Out Results (`scores/layer_01_score.tsv`):**

| Candidate | 1-Step Total | 1-Step Unseen | Per-Step Total | Per-Step Unseen | 10-Step Exact | First Replayable Counterexample |
|---|---:|---:|---:|---:|---:|---|
| `f_A` (ordered A) | `12/12` | `10/10` | `120/120` | `100/100` | `12/12` | `NONE` |
| `f_B` (shuffled B) | `12/12` | `10/10` | `120/120` | `100/100` | `12/12` | `NONE` |
| `f_B_inv` (shuffled B inverse) | `0/12` | `0/10` | `2/120` | `1/100` | `0/12` | `test_00:step=1 pred=(5,2,0) true=(9,2,1)` |
| `memorized_pairs` | `2/12` | `0/10` | `20/120` | `0/100` | `2/12` | `test_00:step=1 pred=(1,1,1) true=(9,2,1)` |
| `no_change` | `0/12` | `0/10` | `0/120` | `0/100` | `0/12` | `test_00:step=1 pred=(15,13,0) true=(9,2,1)` |

- **Replayable Failure / Remaining Ambiguity:** Without sequence order (Dataset B), state-set membership and undirected neighbor adjacency are uniquely identifiable within $\mathcal{F}$, but the **directed arrow of updates (`f_B` vs `f_B_inv`) is fundamentally unidentifiable** on closed reversible cycles; a single ordered pair `(s_0, s_1)` separates them. Observation-boundary diagnostic: hiding `m` causes `24` `(r0, r1)` pairs in Dataset A to split into two distinct successors. Both `f_A` and `f_B_inv` were carried forward to Layer 10.
- **Verdict:** `VERIFIED` (`MICROKERNEL_SASS_PASS`, `XID_DELTA=0`).

### Layer 2 — Which events must precede which others?
- **Observable:** Per-worker local event sequences, event types, and opaque `msg_id` (`traces_standard.tsv`, `traces_heldout.tsv`, `trace_cycle_control.tsv`); `step5_ablation_no_ids.tsv` with `msg_id=REDACTED`, then `step5_restored_ids.tsv`. Excluded: timestamps, global sequence numbers, scheduler choices, and seeds.
- **Supplied by Harness:** Local per-worker order, FIFO / unordered-mailbox semantics, and full cross-worker communication logging.
- **Frozen Predictions (`layer_02_pred.tsv` `21bb0aa39ff0`, `layer_02_step5b_pred.tsv` `4d30adc045b6`):** Exact Warshall transitive closure on `279` Phase 1 pairs (flagging `cyc_00` as `15/15 INCONSISTENT_TRACE` via cycle `A0->A1->B1->B2->A0`), enumerating `{M1: A1->B1, M2: A3->B1}` under Step 5A, and uniquely selecting `M2: A3->B1` in Step 5B.
- **Held-Out Results (`scores/layer_02_phase1_score.tsv`, `scores/layer_02_step5b_score.tsv`):**
  - Phase 1 against all enumerated legal schedules (`10` standard with `3` having `B0<A0` and `7` having `A0<B0`, `60` held-out, `0` cycle control, `56` unordered-mailbox union `{M1:40, M2:16}`): **`279/279` exact claims (`0` invented requirements, `0` missed requirements)**.
  - Step 5B (IDs restored, `16` legal schedules under `M2`): **`28/28` exact claims (`0` errors)**.
- **Replayable Failure / Remaining Ambiguity:** Removing `msg_id` on an unordered mailbox with two indistinguishable sends (`A1`, `A3`) leaves `(A0,B1),(A0,B2),(A1,B1),(A1,B2)` forced (`A1 < A3` locally on A) while rendering `(A2,B1),(A2,B2),(A3,B1),(A3,B2)` ambiguous (`EITHER_ORDER`); restoring `msg_id` snaps all 4 pairs back to `U_BEFORE_V`.
- **Verdict:** `VERIFIED` (`EXACT_PARTIAL_ORDER_PASS`).

### Layer 3 — Can one process measure another?
- **Observable:** Completed update counts `(count_A, count_B)` on 16 nominal training intervals (`train_3A.tsv`, `21.5×` dynamic range `count_A ∈ [2529, 54398]`), and `count_A` alone on 16 nominal held-out intervals (`heldout_3A_A_only.tsv`) and 12 workload-shift intervals (`heldout_3B_shift_A_only.tsv`). Zero timestamps or clock calls in either process.
- **Supplied by Harness:** Shared `memfd`/`MAP_SHARED` `START`/`STOP` boundary events between two independent OS processes pinned via `cpuset` to Spark Grace cores 2 and 3 (no scheduler-prescribed ratio).
- **Frozen Prediction (`layer_03_pred.tsv` `6b5b9cb004e6`):** Relative rate `r_BA = 300652 / 457705 = 0.656869` (`CV = 1.25%`) vs fixed-count baseline `mean_B = 18791`.
- **Held-Out Results (`scores/layer_03_score.tsv`):**
  - Nominal 3A: `pred_B_rate` achieves **`0.622%` median relative error** (`MAE = 753.31`) vs `pred_B_fixed` **`42.221%`** (`MAE = 8461.56`) — **`67.9×` more accurate**.
  - Workload shift 3B (4× heavier loop on B): `pred_B_rate` breaks with **`+215.35%` signed bias** (`MAE = 12437.67`) as the true ratio drops `3.14×` (`0.654022 -> 0.208441`).
- **Replayable Failure / Remaining Ambiguity:** Physical OS preemption created one genuine outlier on `ho3a_14` (`max_rel_err = 59.50%`), and Regime 3B proves an internal rate scale holds only while process dynamics remain stationary; recovering elapsed seconds still requires external calibration.
- **Verdict:** `VERIFIED` (`LIVE_DUAL_CORE_PASS`).

### Layer 4 — Do several internal clocks agree?
- **Observable:** Separate `train_AB.tsv` (`12` runs) and `train_BC.tsv` (`12` separate runs — A and C never observed together!), separate contended-B calibrations (`train_Bcont_AB.tsv`, `train_Bcont_BC.tsv`), and `count_A` alone on `12` clean (`6` short, `6` long) and `12` B-contended (`6` short, `6` long) held-out runs.
- **Supplied by Harness:** Shared `START`/`STOP` boundaries across 3 independent Spark Grace processes (`A` core 2, `B` core 3, `C` core 4) plus a core-3 CPU contender for B-contended runs.
- **Frozen Prediction (`layer_04_pred.tsv` `49dc3a36bba6`):** `r_BA = 0.623507`, `r_CB = 0.860251`, chained `r_CA_chain = 0.536372`, predeclared 3σ Wolfram tolerance `rel_tol_CA = 3.612%` (`+2` counts granularity); contended-B calibration `r_BA_cont = 0.449222` (`-27.95%`), `r_CB_cont = 1.192528` (`+38.63%`), chained `r_CA_cont_chain = 0.535709` (`0.1236%` difference from clean).
- **Held-Out Results (`scores/layer_04_score.tsv`):**
  - Clean: **`11/12` (`91.67%`)** pass `abs_tol_C` (`6/6` long at `0.063%` med rel err; `5/6` short due to 1 OS preemption outlier at `7.11%`); pairwise `B/A` passes `12/12` (`max 0.215%`), `C/B` passes `11/12`.
  - B-contended: End-to-end `A→C` passes **`12/12 (100%)`** (`med_rel_err = 0.070%` clean chain, `0.097%` contended chain) via cancellation, **even while pairwise `B/A` (`7/12`, `max 79.96%`) and `C/B` (`7/12`, `max 398.84%`) fail catastrophically**.
- **Replayable Failure / Remaining Ambiguity:** Demonstrates both (i) why pairwise inspection is mandatory when bridge process B suffers contention, and (ii) that a common speed change of all three processes relative to an outside clock remains unobservable internally.
- **Verdict:** `VERIFIED` (`LIVE_3CORE_TRANSITIVITY_PASS`).

### Layer 5 — Synchronize clocks using exchanged signals
- **Observable:** `160` 4-timestamp exchanges `(a1, b2, b3, a4)` across 8 blinded sessions (`4` exact integer 5A, `2` quantized/drifting 5B with declared `dq=4, eps_r=0.01`, `2` blind integrity 5C). Hidden: true offsets `theta`, asymmetric delays `d_out != d_ret`, and which 5C session had an offset jump.
- **Supplied by Harness:** Nonnegative transit delays, equal tick rates in 5A/5C, and bounded quantization/rate uncertainty in 5B.
- **Frozen Prediction (`layer_05_pred.tsv` `38c08f166f16`):** Exact `[max(b3-a4), min(b2-a1)]`, widened `±3 ± ceil(0.01 * span)` bounds in 5B, symmetric midpoint estimates, and `s5c_0` flagged `EMPTY_INTERSECTION_ASSUMPTION_VIOLATED` at `exch_id=10`.
- **Held-Out Results (`scores/layer_05_score.tsv`):**
  - 5A: **`4/4` (`100%`)** true offsets covered (widths `126..134`), whereas symmetric-delay min-RTT estimation suffered **`53.5–61.0` ticks error (`mean 56.5`)**.
  - 5B: Naive un-widened intervals missed **`2/2` (`0%` coverage)**; widened intervals restored **`2/2` (`100%` coverage)**.
  - 5C: **`s5c_0`** (`+250`-tick offset jump at `exch_id=10`) **detected blind**; **`s5c_1`** covered (`2474 ∈ [2409, 2492]`).
- **Replayable Failure / Remaining Ambiguity:** Under persistent delay asymmetry (`d_out > d_ret`), the interval width shrinks only to `min(d_out) + min(d_ret)` and cannot collapse to zero without an independent symmetry calibration.
- **Verdict:** `VERIFIED` (`BOUNDED_OFFSET_PASS`).

### Layer 6 — Recover a map from signals
- **Observable:** Partial RTT probe tables on a 14-node permuted logical network (`N00..N13`): `6A-1` (`73` observed, `18` held-out), `6A-2` (`73` observed, `18` held-out incl. `2` edges), and `6B` (`608` jittered probes across `76` pairs, `15` held-out).
- **Supplied by Harness:** Single local probe clock, shortest-path routing, zero reply processing delay, nonnegative queueing jitter in `6B`.
- **Frozen Predictions (`layer_06_edges.tsv` `75ec842ce1d2`, `layer_06_dist_pred.tsv` `97e2cd96655b`):** `M_6A1` (`20` edges), `M_6A2_min` (`19` edges, recovering triangle-forced `N05-N10`), `M_6A2_alt` (`21` edges), `M_6B_min` (`18` transitive-reduction edges), and `M_6B_alt` (`42` edges preserving `24` Wolfram-verified metric-equivalent tie chords).
- **Held-Out Results (`scores/layer_06_score.tsv`):**
  - `M_6A1`: **`1.0000` P, `1.0000` R, `1.0000` F1, `18/18` (`100%`)** held-out distances (`MAE=0`).
  - `M_6A2_min`: **`1.0000` P, `0.9500` R, `0.9744` F1, `17/18`** held-out (missed only the unobservable redundant chord).
  - `M_6B_min` (`1.0000` P, `0.9000` R) & `M_6B_alt` (`0.4762` P, `1.0000` R): **both achieved `15/15` (`100%`, `MAE=0`)** held-out RTTs.
- **Replayable Failure / Remaining Ambiguity:** Shortest-path RTTs alone cannot separate `M_6B_min` from `M_6B_alt` on tie chords (`N02-N13=3` tying `N02-N08-N13=2+1`, `N12-N13=2` tying `N12-N08-N13=1+1`). Both were carried forward to Layer 8. This map describes logical communication topology, not physical distance.
- **Verdict:** `VERIFIED` (`NETWORK_GEOMETRY_PASS`).

### Layer 7 — Infer dimension from the growth of neighborhoods
- **Observable:** Five blinded probe graphs (`blind_net_1..5`, `N ∈ {48, 101, 1681, 6142, 42875}`) with permuted vertex IDs and `~1%` randomly dropped edges on the large 2D/3D grids (`27/3280` and `1256/124950`).
- **Supplied by Harness:** Local `rtt=2` edge probes and node counts `N`; topology labels completely hidden.
- **Frozen Predictions (`layer_07_pred.tsv` `d28fb28534b9`, `layer_07_curves.tsv` `77834476cb97`):** 5 interior centers × `r=1..16` BFS ball counts and doubling slopes.
- **Held-Out & True-Map Comparison (`scores/layer_07_score.tsv` — `5/5 EXACT`):**
  - `blind_net_1` (`Cayley_deg3_d11`, `6142` nodes): `NO_STABLE_DIMENSION_EXPONENTIAL_TREE_GROWTH` (`dr48 = 16.6522` exact match to `3*2^r - 2`).
  - `blind_net_2` (`2D_grid_41x41`, `1681` nodes, `27` dropped): `STABLE_DIM_2` (`slope_rec = 1.8683` vs `slope_true = 1.8538`, `delta = +0.0145`).
  - `blind_net_3` (`3D_cube_35x35x35`, `42875` nodes, `1256` dropped): `STABLE_DIM_3` (`slope_rec = 2.7401` vs `slope_true = 2.7497`, `delta = -0.0096`).
  - `blind_net_4` (`1D_line_101`, `101` nodes): `STABLE_DIM_1` (`slope_rec = 0.9313` vs `slope_true = 0.9315`, `delta = -0.0002`).
  - `blind_net_5` (`4x12_strip_control`, `48` nodes): `NO_STABLE_DIMENSION_BOUNDARY_DOMINATED_SMALL_GRAPH` (saturates at `48/48` by `r=10`).
- **Replayable Failure / Remaining Ambiguity:** Over finite radii `r ∈ [4..12]`, discrete L1 lattice surface terms (`2r^2` in 3D) depress empirical slopes below integer asymptotic limits (`2.75 < 3.00`); comparing recovered vs true maps proved `>91%` of the gap is finite-radius curvature rather than `~1%` mapping error.
- **Verdict:** `VERIFIED` (`INTRINSIC_DIM_5OF5_PASS`).

### Layer 8 — Predict how a disturbance travels
- **Observable:** Source IDs for `8A` (`4` sources incl. `N02, N12`), `8B` (disconnected `N14, N15`), `8C` (no-flip), and `8D` (`1` calibration `b0`/`b1` trace + `3` held-out `b0` sources).
- **Supplied by Harness:** Identical twin-copy coupling, double-buffered 1-hop/round relay, and frozen Layer 6 maps `{M_6A1, M_6A2_min, M_6B_min, M_6B_alt}`.
- **Frozen Prediction (`layer_08_pred.tsv` `e5a84f287f95`):** Exact BFS arrival rounds for all 4 carried-forward maps, `8B`/`8C` `-1` controls, localized `u_filt = N07`, and both `M_6A1_unfiltered` and `M_6A1_filtered` (`G \ {N07}`) on `8D`.
- **Held-Out Results (`scores/layer_08_score.tsv`):**
  - `8A`: `M_6A1` **`56/56`** (`0` early/late/missing/spurious); `M_6A2_min` `55/56` (`1` early); **`M_6B_min` `53/56` (`3` early)**; **`M_6B_alt` `21/56` (`35` late)**.
  - `8B` disconnected & `8C` no-flip: `M_6A1` **`16/16`** and **`14/14`** (`0` spurious arrivals).
  - `8D` relay filter (`TRUE_FILTER_NODE = N07`, exact match): `M_6A1_unfiltered` `28/42` (`11` late + `3` missing) vs `M_6A1_filtered` **`42/42` (`100%`)**.
- **Replayable Failure / Remaining Ambiguity:** 1-hop synchronous relay broke Layer 6B's RTT metric tie completely (`M_6B_min` missed true tie chords -> 3 early arrivals; `M_6B_alt` invented 22 fake chords -> 35 late arrivals), while `8D` separated structural influence (`b1` across `N07`) from perturbation transmission (`b0` blocked by `N07`).
- **Verdict:** `VERIFIED` (`INFLUENCE_HORIZON_PASS`).

### Layer 9 — Detect a change in the map
- **Observable:** Before/after partial probes across 8 privately shuffled trials (`RTT_WINDOW = 10` censoring), `96` held-out untouched pairs (`12`/trial), and Phase 2 minimal-probe output (`phase2_probe_result.tsv`).
- **Supplied by Harness:** Baseline 20-edge Layer 6 weighted network and `RTT_WINDOW = 10` censoring semantics.
- **Frozen Predictions (`layer_09_phase1_trials.tsv` `b131266a5f84`, `layer_09_phase1_heldout.tsv` `398b5b841958`, `layer_09_phase2_pred.tsv` `0c9f03ec57c1`):**
  - Phase 1: `trial_05, 06, 08` = `NO_CHANGE`; `trial_02` = `EDGE_ADDED(N00,N01,1)`; `trial_03` = `LINK_DELAYED(N03,N07,3)`; `trial_04` = `LINK_DELAYED(N01,N05,3)`; `trial_07` = `EDGE_REMOVED(N02,N08)`; **`trial_01` = `AMBIGUOUS_REMOVED_OR_DELAYED_GT_WINDOW(N00,N03)`**, proposing minimal probe **`HOP_RELAY N00 N03 1`** (and `EXTENDED_RTT N00 N03 40`).
  - Phase 2: Probe returned `HOP_RELAY=1`, `EXTENDED_RTT=12` -> resolved **`LINK_DELAYED(N00, N03, new_w=6)`**, updating `(N00, N07)` from `18 -> 14`.
- **Held-Out Results (`scores/layer_09_score.tsv`):** **`0/3` false alarms**, **`8/8` edge localization**, **`8/8` conditions exact**, **`96/96` (`100%`)** untouched held-out RTTs exact (`95/96` in Phase 1 before disambiguating `trial_01`).
- **Replayable Failure / Remaining Ambiguity:** Inside `RTT_WINDOW = 10`, a severed link `N00--N03` and a delayed link (`w=6`, `RTT=12`) are provably indistinguishable; one single targeted hop-relay probe (`HOP_RELAY N00 N03 1`) breaks the tie.
- **Verdict:** `VERIFIED` (`INTERVENTION_CENSORING_PASS`).

### Layer 10 — Compress the history and predict a new run
- **Observable:** `8` training history runs (`7,168` node-steps) + `16` fresh held-out runs (`t=0` starts `2,016` bits + `128` sparse external inputs `1,792` bits = `3,808` bits side info); true held-out payload (`16×64×14×9 = 129,024` bits = `16,128` B) and `129,024`-bit hardware-random control (`random_control.bin`) sealed until scoring.
- **Supplied by Harness:** Canonical LSB-first bit packing, identical side-information convention across all 4 codecs, and `0`-bit-error reconstruction gate.
- **Frozen Predictions (`layer_10_model.bin` `31925cfa2da3` = `36` B / `288` bits; `layer_10_pred_fA.bin` `9a05488b881a`; `layer_10_pred_fBinv.bin` `a8e8cc26b0e0`):** Zero training history errors (`0/7,168`) for `f_A`; blind 16-run rollouts frozen for both `f_A` and carried-forward `f_B_inv`.
- **Held-Out Results (`scores/layer_10_score.tsv`):**

| Dataset | Codec | Model Bits | Side Info Bits | Payload / Resid Bits | Total Bits | Ratio vs Payload | Blind Bit Errors | Recon Bit Errors |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `heldout_truth` | **`mdl_generative_fA`** | `288` | `3,808` | `16` | **`4,112`** | **`31.38×`** | **`0 / 129,024`** | **`0`** |
| `heldout_truth` | `mdl_fA_1run_standalone` | `288` | `238` | `1` | `527` | `15.30×` | `0 / 8,064` | `0` |
| `heldout_truth` | `mdl_fA_amort_per_run` | `18` | `238` | `1` | `257` | `31.38×` | `0 / 8,064` | `0` |
| `heldout_truth` | `lookup_table_local` | `19,437` | `3,808` | `14,426` | `37,671` | `3.43×` | `10` misses | `0` |
| `heldout_truth` | `lookup_table_node` | `113,482` | `3,808` | `100,790` | `218,080` | `0.59×` | `9,606` misses | `0` |
| `heldout_truth` | `raw_trace` | `0` | `3,808` | `129,024` | `132,832` | `0.97×` | `0` | `0` |
| `heldout_truth` | `mdl_generative_fBinv` | `288` | `3,808` | `129,040` | `133,136` | `0.97×` | `50,126` | `0` |
| `heldout_truth` | `gzip -9` (`16,169` B) | `0` | `3,808` | `129,352` | `133,160` | `0.97×` | `0` | `0` |
| `random_control` | `mdl_generative_fA` | `288` | `3,808` | `129,040` | `133,136` | `0.97×` | `64,271` (`49.81%`) | `0` |
| `random_control` | `raw_trace` | `0` | `3,808` | `129,024` | `132,832` | `0.97×` | `0` | `0` |
| `random_control` | `gzip -9` (`16,170` B) | `0` | `3,808` | `129,360` | `133,168` | `0.97×` | `0` | `0` |

- **Runtime (Tracked Separately — 5 Trials, Spark Grace ARM64):** `mdl_generative_fA` rollout median **`479.89 us`** (`min=469.63 us`, `max=505.00 us`) vs `raw_copy` **`6.34 us`** (confirming compression ratio alone does not beat raw memory copy) and `gzip -dc` **`1.95 ms`** (`4.07×` faster than `gzip -dc`).
- **Replayable Failure / Remaining Ambiguity:** Carried-forward wrong-direction `f_B_inv` fails on `50,126` bits (`0/16` exact runs, `133,136` bits), and the hardware-random control (`64,271` bit errors = `49.81%`) proves neither the generative model nor `gzip -9` can beat Shannon entropy (`total_bits >= 129,024`).
- **Verdict:** `VERIFIED` (`PREDICTIVE_COMPRESSION_31X_PASS`).

---

## Formal Lean 4 Proofs, Wolfram Receipts, Seeds & Reproducibility Manifest

- **Lean 4.36.0 Formal Proofs ([`proofs/ClockFreeLayers.lean`](proofs/ClockFreeLayers.lean), [`receipts/lean_verify_receipt.md`](receipts/lean_verify_receipt.md)):**
  - `12/12` kernel-checked theorems (`sorry_count: 0`, `native_decide_count: 0`, `#print axioms`: `axioms: [propext, Classical.choice, Quot.sound]`, zero non-standard axioms).
  - `broken_model_controls` (`negative_controls`, `3/3` `REFUTED_AS_EXPECTED`, `refuted: true`): `neg_ctrl_layer1_nonbijective`, `neg_ctrl_layer2_cycle_zero_extensions`, `neg_ctrl_layer5_symmetric_fails_on_asymmetric`.
- **Wolfram Language `math-check` Receipts ([`receipts/wolfram_checks.md`](receipts/wolfram_checks.md)):** Verbatim queries and outputs for all combinatorics, tolerances, lattice ball volumes, F1 scores, and MDL compression ratios.
- **Physical GB10 GPU Receipt ([`receipts/gb10_layer01_receipt.md`](receipts/gb10_layer01_receipt.md)):** `MICROKERNEL_SASS_PASS`, `XID_DELTA=0`, `fault=0x0`, `bwhz=0 hazards`, `spark-window=20261129T214128Z-09864d`.
- **Hardware-Drawn Reproducible Seeds ([`harness_unsealed/seeds.tsv`](harness_unsealed/seeds.tsv)):** Master seed `0x4cd8005b8ff55ee1` (`5537176135109271265`) and all 11 derived layer/shuffle seeds.
- **Single-Command Replay Gate ([`replay_all.sh`](replay_all.sh)):** `PASS REPLAY_GATE ALL_OK (freeze_seals=21 om2_bins=13 layers_verified=10/10)`.
- **Integrity Manifest:** [`SHA256SUMS.txt`](SHA256SUMS.txt) (`shasum -a 256 -c experiments/clock_free_layers/SHA256SUMS.txt` from repository root).
