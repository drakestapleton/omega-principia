# Lean 4 Formal Verification Receipt — `ClockFreeLayers.lean`

- **Toolchain:** `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Host:** `spark-b87b` (`Linux aarch64`, `taskset -c 0,1 nice -n 10`)
- **File:** `experiments/clock_free_layers/proofs/ClockFreeLayers.lean`
- **Exit Code:** `0` (`PASS`, `12/12` theorems: `9` positive invariants + `3` broken-model negative controls)
- **`sorry_count: 0`**, **`native_decide_count: 0`**
- **`#print axioms`:** `axioms: [propext, Classical.choice, Quot.sound]` (strictly standard core axioms; Layer 2 theorems depend on `[]` — zero axioms)
- **`broken_model_controls` (`negative_controls`, `3/3` `REFUTED_AS_EXPECTED`, `refuted: true`):**
  1. `ClockFreeLayers.neg_ctrl_layer1_nonbijective` — broken Layer 1 rule dropping mode bit `m` collapses distinct states (`0 != 256`): `REFUTED_AS_EXPECTED` (`refuted: true`)
  2. `ClockFreeLayers.neg_ctrl_layer2_cycle_zero_extensions` — broken Layer 2 cyclic trace (`A0->A1->B1->B2->A0`) admits `0` legal linear schedules: `REFUTED_AS_EXPECTED` (`refuted: true`)
  3. `ClockFreeLayers.neg_ctrl_layer5_symmetric_fails_on_asymmetric` — broken symmetric-delay midpoint estimator misses true offset under asymmetric transit delays (`dout=120, dret=6`): `REFUTED_AS_EXPECTED` (`refuted: true`)

## Model-to-System Link

1. **Layer 1 (`l1_step`, `l1_inv`):** Exact bit-for-bit transcription of recovered rule `f_A = (sw0=0, a0=10, x0=15, sw1=0, a1=5, x1=9, gid=2, ord=0)` and inverse `f_B_inv = (sw0=0, a0=6, x0=15, sw1=0, a1=11, x1=9, gid=2, ord=1)` from `frozen/layer_01_A_rules.tsv` and `frozen/layer_01_B_rules.tsv`.
2. **Layer 2 (`fifoPreds`, `cyclicPreds`, `validM1`, `validM2`):** Exact 6-event FIFO poset, 4-cycle negative control, and Step 5A unordered-mailbox matchings from `public_obs/layer_02/`.
3. **Layer 5 (`layer5_cristian_interval_sound`, `layer5_symmetric_bias_exact`):** Exact integer 4-timestamp clock exchange bounds `[b3 - a4, b2 - a1]` from `inference_src/infer_l05.om`.

## Verbatim `#print axioms` Output

```text
Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
'ClockFreeLayers.layer1_left_inv' depends on axioms: [propext]
'ClockFreeLayers.layer1_right_inv' depends on axioms: [propext]
'ClockFreeLayers.layer1_disjoint_everywhere' depends on axioms: [propext]
'ClockFreeLayers.neg_ctrl_layer1_nonbijective' depends on axioms: [propext]
'ClockFreeLayers.layer2_fifo_extensions_eq_10' does not depend on any axioms
'ClockFreeLayers.layer2_b0_before_a0_eq_3' does not depend on any axioms
'ClockFreeLayers.layer2_a0_before_b0_eq_7' does not depend on any axioms
'ClockFreeLayers.layer2_unordered_mailbox_ambiguity' does not depend on any axioms
'ClockFreeLayers.neg_ctrl_layer2_cycle_zero_extensions' does not depend on any axioms
'ClockFreeLayers.layer5_cristian_interval_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockFreeLayers.layer5_symmetric_bias_exact' depends on axioms: [propext, Quot.sound]
'ClockFreeLayers.neg_ctrl_layer5_symmetric_fails_on_asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
```
