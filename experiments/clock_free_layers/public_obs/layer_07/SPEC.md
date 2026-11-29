# Layer 7 Blind Specification — Intrinsic Dimensionality & Neighborhood Growth from Blinded RTT Probes

## Probe Semantics

- Five blinded undirected networks (`blind_net_1..blind_net_5`) with randomly permuted network IDs and randomly permuted vertex IDs `0..N-1`.
- Each file (`blind_net_k_probes.tsv`) has schema `u\tv\trtt` containing local 1-hop RTT probes (`rtt = 2`, unit link delay = 1 tick).
- On larger networks, a small fraction (`~1%`) of 1-hop probes may be randomly dropped so recovered-map vs. true-map neighborhood growth can be isolated cleanly.

## Blinded Networks (ZERO Topology Labels)

| blind_id | file | nodes (`N`) | observed_probe_edges |
|---|---|---:|---:|
| `blind_net_1` | `blind_net_1_probes.tsv` | `6142` | `6141` |
| `blind_net_2` | `blind_net_2_probes.tsv` | `1681` | `3253` |
| `blind_net_3` | `blind_net_3_probes.tsv` | `42875` | `123694` |
| `blind_net_4` | `blind_net_4_probes.tsv` | `101` | `100` |
| `blind_net_5` | `blind_net_5_probes.tsv` | `48` | `80` |

*Private truth (`blind_net_k -> true_type` and complete true edge lists) is sealed in `scorer_private/layer_07/`.*
