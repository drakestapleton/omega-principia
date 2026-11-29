# Layer 8 Blind Specification — Coupled Twin-Copy Influence Horizon & Relay Filtering

## Synchronous Double-Buffered 1-Hop/Round Semantics

1. **Coupled Twin Copies**: Two identical copies of the Layer 6 14-node logical network (`N00..N13`) run the exact same synchronous double-buffered 1-hop/round update rule (`prev_buf -> next_buf`), with identical initial states and zero cross-copy communication.
2. **Perturbation & First-Divergence Round**:
   - At round `0`, Copy 2 flips a single 1-bit channel (`b0` or `b1`) at `source_node` (or flips `NONE` in the negative control).
   - Each round `t = 1..20`, every node synchronously updates its next buffer from its previous buffer and the previous buffers of its immediate 1-hop graph neighbors (`next[u] = prev[u] | OR_{v in N(u)} relay(v, prev[v])`).
   - The observable for each worker `w` is `first_diff_round` (`0` at source, `1, 2, ...`, or `NEVER` if Copy 1 and Copy 2 remain identical on that bit channel through round `20`).
3. **Relay Filter Semantics (Arm 8D)**:
   - One hidden non-leaf relay node `u_filt ∈ {N00..N13}` masks bit `b0` (neither accepts nor forwards `b0` to neighbors), while still forwarding bit `b1` normally.
   - Consequently, `b1` propagates on the full structural graph `G`, whereas `b0` propagates only along paths avoiding `u_filt` (`G \ {u_filt}`).

## Provided Blind Datasets

- `tasks_8A_8B_8C.tsv` (`arm\tcase_id\tsource_node\tflip_bit\tn_nodes`, `6` tasks):
  - **8A (`standard_flip`)**: 4 `b0`-flip tasks on `N00..N13` (including `N02` and `N12`).
  - **8B (`disconnected_ctrl`)**: 1 `b0`-flip task on 16 nodes (`N00..N13` plus isolated pair `N14--N15` with zero edges to `N00..N13`).
  - **8C (`no_flip_ctrl`)**: 1 identical-twin negative control (`flip_bit=NONE`) on `N00..N13`.
- `diag_8D_calibration.tsv` (`bit_channel\tsource_node\tworker\tfirst_diff_round`, `28` rows = `2 × 14`): calibration trace from a single source showing both `b0` (filtered) and `b1` (unfiltered) arrival rounds across `N00..N13`.
- `tasks_8D_heldout.tsv` (`case_id\tsource_node\tbit_channel`, `3` tasks): 3 fresh held-out `b0`-flip sources on the filtered network.

*Private truth (`u_filt` and all held-out first-divergence rounds) is sealed in `scorer_private/layer_08/truth_l08.tsv`.*
