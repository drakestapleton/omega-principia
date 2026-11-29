# Layer 9 Blind Specification (Phase 1) — Before/After Structural Intervention Detection & Finite-Window Censoring

## Baseline Network & Observation Semantics

1. **Before-Network Baseline**: The 14-node weighted network (`N00..N13`, 20 undirected edges) from Layer 6, provided in `baseline_edges.tsv` (`node_u\tnode_v\tweight`).
2. **Eight Privately Shuffled Blinded Trials (`trial_01..trial_08`)**:
   - Each trial compares `before_probes.tsv` (baseline network) against `after_probes.tsv` (post-intervention network) across `79` observed node pairs (`12` untouched pairs per trial are held out in `heldout_untouched_pairs.tsv`, `96` held-out pairs total).
   - **Finite-Window Censoring (`RTT_WINDOW = 10` ticks)**:
     - For each observed pair `(u, v)`, `probe_type = rtt` reports `2 * d_w(u, v)` if `<= 10`, else `TIMEOUT`.
     - `probe_type = hop` reports unweighted shortest-path hop count `d_hop(u, v)` ONLY when `2 * d_w(u, v) <= 10` (pairs that `TIMEOUT` have NO hop probe in Phase 1).
3. **Possible Trial Interventions** (privately shuffled across `trial_01..trial_08`):
   - `NO_CHANGE` (3 trials): network unchanged (false-alarm control).
   - `EDGE_REMOVED` (1 trial): one edge removed (within-window detour observable).
   - `EDGE_ADDED` (1 trial): one new unit-delay edge (`w = 1`) added.
   - `LINK_DELAY_INCREASED` (2 trials): one edge's link delay increased within `RTT_WINDOW = 10` (`hop = 1` preserved, `rtt` increases).
   - `CENSORED_AMBIGUOUS` (1 trial): one edge is EITHER removed OR its delay is increased beyond `RTT_WINDOW = 10`, producing `TIMEOUT` with no Phase 1 hop probe so `EDGE_REMOVED` vs. `LINK_DELAYED_GT_WINDOW` are observationally indistinguishable in Phase 1!

## Provided Blind Datasets

- `baseline_edges.tsv` (`node_u\tnode_v\tweight`, `20` rows)
- `before_probes.tsv` (`trial_id\tprobe_type\tnode_u\tnode_v\tvalue`, `1021` rows)
- `after_probes.tsv` (`trial_id\tprobe_type\tnode_u\tnode_v\tvalue`, `1009` rows)
- `heldout_untouched_pairs.tsv` (`trial_id\tnode_u\tnode_v`, `96` rows — pairs only, NO after-values!)

*Private truth (`TRIAL_META` labels, modified edges, true censored cause, and `96` held-out after-RTTs) is sealed in `scorer_private/layer_09/truth_l09.tsv`.*
