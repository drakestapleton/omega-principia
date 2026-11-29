# Layer 1 Blind Specification — Deterministic Reversible Micro-Update Recovery

## State Space

Each system state is a 9-bit tuple `(r0, r1, m)`:
- `r0`: 4-bit unsigned integer (`u4`, `0..15`, arithmetic modulo 16)
- `r1`: 4-bit unsigned integer (`u4`, `0..15`, arithmetic modulo 16)
- `m`: 1-bit mode flag (`u1`, `0..1`)

Packed integer representation (512 states, `0..511`):
```
s = (m << 8) | (r1 << 4) | r0
```

## Declared Rule Family `F` (`4,718,592` Bijections Closed Under Inversion)

Every rule `f ∈ F` is parameterized by an 8-tuple `(sw0, a0, x0, sw1, a1, x1, gid, ord)`:
- `sw0, sw1 ∈ {0, 1, 2}`:
  - `0`: no swap
  - `1`: swap registers after affine/XOR update (`swap_after`)
  - `2`: swap registers before affine/XOR update (`swap_before`)
- `a0, a1 ∈ {0..15}`: additive constant modulo 16
- `x0, x1 ∈ {0..15}`: 4-bit bitwise XOR mask
- `gid ∈ {0, 1, 2, 3}`: mode predicate `mode_pred(u0, u1, gid) ∈ {0, 1}`:
  - `0`: `0` (constant zero)
  - `1`: `1` (constant one)
  - `2`: `(u0 & 1) ^ (u1 & 1)` (parity XOR of LSBs)
  - `3`: `1` if `u0 == u1` else `0`
- `ord ∈ {0, 1}`: update order:
  - `0`: `Reg-then-Mode`
  - `1`: `Mode-then-Reg`

### Register Update `reg_step(r0, r1, sw, a, x)`
1. If `sw == 2`: `(p0, p1) = (r1, r0)`; else `(p0, p1) = (r0, r1)`.
2. `q0 = (p0 + a) & 15`
3. `q1 = p1 ^ x`
4. If `sw == 1`: return `(q1, q0)`; else return `(q0, q1)`.

### Full Step `f(r0, r1, m)`
- If `ord == 0` (`Reg-then-Mode`):
  - `(u0, u1) = reg_step(r0, r1, sw_m, a_m, x_m)`
  - `m1 = m ^ mode_pred(u0, u1, gid)`
  - return `(u0, u1, m1)`
- If `ord == 1` (`Mode-then-Reg`):
  - `m1 = m ^ mode_pred(r0, r1, gid)`
  - `(u0, u1) = reg_step(r0, r1, sw_{m1}, a_{m1}, x_{m1})`
  - return `(u0, u1, m1)`

Every `f ∈ F` is a bijection on `{0..511}`, and `F` is closed under inversion (`f^-1 ∈ F`).

## Provided Blind Datasets

- `dataset_A_ordered.tsv` (`run_id\tr0\tr1\tm`, 146 rows across 8 training runs `train_00..train_07`): committed state snapshots in update order within each run (no step index, no timestamps, no code).
- `dataset_B_shuffled.tsv` (`run_id\tr0\tr1\tm`, 146 rows across 8 training runs `train_00..train_07`): exact same training snapshots, independently Fisher-Yates shuffled within each `run_id` (clock-free, order-free sets).
- `heldout_starts.tsv` (`test_run_id\tr0\tr1\tm`, 12 rows `test_00..test_11`): `t=0` initial states only for 12 held-out 10-step trajectories (`t=1..10` held out in private scorer vault).
