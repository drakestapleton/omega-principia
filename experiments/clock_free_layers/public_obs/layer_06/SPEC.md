# Layer 6 Blind Specification — Shortest-Path Network Geometry & Metric Equivalence

## Network Routing & Probe Semantics

1. **Logical Network**: Connected undirected graph on 14 nodes with randomly permuted opaque labels `N00..N13` (`91` unordered node pairs).
2. **Routing & Single-Clock RTT**: Messages follow shortest-path routing with zero reply processing delay. Each probe measures round-trip time `RTT = 2 * dist(u, v) + q` on a single local clock (`q >= 0` queueing jitter).

## Regimes & Provided Blind Datasets

1. **6A-1 (`unit_all_edges_obs`)**:
   - Unit link delay `w(e) = 1` tick, zero queueing jitter (`q = 0`), so `RTT(u, v) = 2 * d(u, v)`.
   - `probes_6A1.tsv` (`node_u\tnode_v\trtt`, `73` rows): includes all 1-hop edges (`RTT = 2`) plus multi-hop pairs.
   - `heldout_6A1.tsv` (`node_u\tnode_v`, `18` rows): held-out multi-hop pairs (predict exact `RTT` / distance).
2. **6A-2 (`unit_edges_heldout`)**:
   - Same 14-node unit-delay graph (`q = 0`).
   - `probes_6A2.tsv` (`node_u\tnode_v\trtt`, `73` rows) and `heldout_6A2.tsv` (`node_u\tnode_v`, `18` rows): held-out set includes `2` actual 1-hop edges (at least one triangle-forced by observed multi-hop paths and one redundant chord whose absence leaves all other observed RTTs unchanged) plus multi-hop pairs.
3. **6B (`weighted_jitter`)**:
   - Same 14-node base topology with unequal positive integer link weights `w(e) ∈ {1, 2, 3, 4}` and nonnegative queueing jitter `q >= 0` (`q = 0` occurs at least once among the 8 repeated probes per observed pair).
   - `probes_6B.tsv` (`node_u\tnode_v\tprobe_idx\trtt`, `608` rows = `76` pairs × `8` probes) and `heldout_6B.tsv` (`node_u\tnode_v`, `15` rows).
   - Note: Under shortest-path RTTs, a weighted chord `e* = (u, v)` whose weight equals an existing multi-hop path `w(e*) == d(u, z) + d(z, v)` is metric-equivalent to `G \ {e*}` and cannot be uniquely identified from all-pairs shortest-path distances alone.

*Private truth (true edge lists, weights, slack chord identity, and held-out RTTs) is sealed in `scorer_private/layer_06/truth_l06.tsv`.*
