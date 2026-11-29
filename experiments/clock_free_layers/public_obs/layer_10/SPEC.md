# Layer 10 Blind Specification (Phase 10A) — Predictive Compression of a Coupled Networked Dynamical System

## Coupled 14-Node Dynamical System

1. **State Space**: 14 nodes (`N00..N13`) coupled over the Layer 6 20-edge network (`M_6A1`). Each node `v ∈ {0..13}` holds a 9-bit local state `s_t(v) = (m << 8) | (r1 << 4) | r0` (`0..511`).
2. **Synchronous Double-Buffered Step (`t -> t+1`, `t = 0..63`)**:
   - Compute neighbor-coupling parity bit `c_t(v) = XOR_{u ∈ N(v)} (r0_t(u) & 1)`.
   - Apply declared sparse external input `ext_t(v) ∈ {0, 1}` (`1` if `(run_id, t, v)` appears in `*_inputs.tsv`, else `0`).
   - Set `m_in = m_t(v) ^ c_t(v) ^ ext_t(v)`.
   - Compute `s_{t+1}(v) = f(r0_t(v), r1_t(v), m_in)` where `f` is the Layer 1 local reversible rule.

## Canonical Binary Bit-Packing Convention (`heldout_truth.bin`, `16,128` Bytes)

The 16 held-out runs (`ho_00..ho_15`) over steps `t = 1..64` and nodes `N00..N13` contain exactly `16 × 64 × 14 × 9 = 129,024` bits = **`16,128` bytes** (zero padding bits):
- Loop order: `for run_idx in 0..15`, `for step in 1..64`, `for node in 0..13`, `for bit_k in 0..8`:
  - `bit = (s_{run_idx, step, node} >> bit_k) & 1` (LSB-first)
  - Global bit index `b = (((run_idx * 64 + (step - 1)) * 14 + node) * 9 + bit_k)`
  - Stored in `bin[b >> 3]` at bit position `b & 7` (`bin[b >> 3] |= (bit << (b & 7))`).

## Side-Information Accounting & Predeclared Accuracy Target

- All 4 codecs (raw canonical binary, general-purpose compressor, observed-transition lookup table built from `history_traces.tsv` + `history_inputs.tsv`, and recovered-law predictive codec) MUST be accounted on the exact same `16,128`-byte (`129,024`-bit) held-out payload, explicitly charging model description + initial state (`16 × 14 × 9 = 2,016` bits) + external inputs + residual bits.
- **Predeclared Target**: `0` bit errors (`129,024 / 129,024` exact bits) on blind prediction of `heldout_truth.bin`, and `100%` bit-exact lossless reconstruction (`SHA-256` match) for the predictive codec, contrasted against the `16,128`-byte hardware-random control (`random_control.bin`, sealed until Layer 10 scoring).

## Provided Blind Datasets

- `history_traces.tsv` (`run_id\tstep\tnode\ts`, `7,280` rows: `8` runs `hist_00..hist_07`, `t = 0..64`)
- `history_inputs.tsv` (`run_id\tstep\tnode\text`, `64` rows: `8` sparse inputs/run)
- `heldout_starts.tsv` (`run_id\tnode\ts`, `224` rows: `16` runs `ho_00..ho_15`, `t = 0` ONLY)
- `heldout_inputs.tsv` (`run_id\tstep\tnode\text`, `128` rows: `8` sparse inputs/run)

*Private truth (`heldout_truth_traces.tsv`, `heldout_truth.bin`, and `random_control.bin`) is sealed in `scorer_private/layer_10/`.*
