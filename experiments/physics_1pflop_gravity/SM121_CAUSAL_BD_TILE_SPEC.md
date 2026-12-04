# Lossless NVFP4 E2M1 2:4 Sparse 4D Causal-Set Benincasa–Dowker Tile Specification (Workload 1 for SM121)

- **Lane:** `gravity-causal`
- **Pure Seeded `OM-2` Reference Source:** `src/omsci_phys_gravity_sm121_tiles.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `max_regs=12`, `reg_over=0`)
- **Geometry / Payload:** `8,192 x 64 B = 524,288 B` (`OMMA.SF.SP.168128` 2:4 sparse NVFP4 E2M1)

## Exact 64-Byte Per-Tile Layout (`t in 0..8191`)
Matches `@sm121-metal` (#10) and `omsci_lhc_1pflop_highforce_gb10.om` byte-for-byte:
- **Bytes `0..31` (32 B = 64 nibbles, `R4..R11`):** Sparse Matrix `A` — 64 lossless NVFP4 E2M1 nibbles `q0 | (q1 << 4)` encoding `bd4_a_entry(t, j) in {-1, +1}` for `j = 0..63` (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`).
- **Bytes `32..47` (16 B = 32 nibbles, `R12..R15`):** Dense Matrix `B` — 32 lossless NVFP4 E2M1 nibbles encoding `bd4_b_entry(t, j)` for `j = 0..31` (flipped by `mode=1`, zeroed in `mode=2`).
- **Bytes `48..51` (4 B, `R2`):** 2:4 sparsity metadata `0x44444444` (selects positions `(0, 1)` of every 4-element group).
- **Bytes `52..55` (4 B, `R3`) & `56..59` (4 B, `R58`):** E4M3 unit scale factors `0x38383838` (`1.0` exact).
- **Bytes `60..63` (4 B):** Little-endian `u32 iters_m1`.

## Exact 4D Causal-Set Physics Formula (`t in 0..8191`, `j in 0..63`)
- `shift = (t >> 2) & 15` (4D causal hypercube $B_4 = \{0,1\}^4$ lightcone shift, constant across each 4-thread K-group)
- `h_layer = (t >> 6) & 3` (4-layer causal-horizon boundary depth $r \in \{0,1,2,3\}$)
- `kr_phase = (t >> 8) & 3` (3-layer Kleitman–Rothschild middle-layer curvature regime $b = \text{kr\_phase}+1 \in \{1,2,3,4\}$)
- `u = ((j >> 4) ^ shift) & 15`, `v = (j ^ (shift >> 1)) & 15`
- **Causal comparability on $B_4$:** $u \prec_{B_4} v \iff u \neq v \land (u \mathbin{\&} v) = u$, Hamming separation $h = \mathrm{popcount}_4(u \oplus v)$, order-interval cardinality $|I(u,v)| = 2^h - 2 \in \{0, 2, 6, 14\}$.
- **`bd4_a_entry(t, j)`:**
  - If $u \prec v$ or $v \prec u$ (future/past causal cone, honoring exact $S_{\mathrm{BD}}^{(4)}(C^{\mathrm{op}}) = S_{\mathrm{BD}}^{(4)}(C)$): `-1` for $h \le 2$ (links $c_1=-1$ & 4-diamonds $c_3=-16$), `+1` for $h \ge 3$.
  - Else (spacelike Cauchy-horizon pair): `par = popcount4((u ^ v) & (h_layer | 1)) & 1`; if `(kr_phase & 1) == 0` return `+1` when `par == 0` else `-1`, else return `-1` when `par == 0` else `+1`.
- **`bd4_b_entry(t, j)` (`j = 0..31`):**
  - Equals `-bd4_a_entry(t, j)` when $u \prec v \land h = 3$ (alternating $N_4$ $+8$ sign on deep future-cone pairs), and `bd4_a_entry(t, j)` otherwise.

## Verified Bit-Exact CPU Reference Checksums (MacBook `a64macos` Pure `OM-2`)
- **Direct $B_4$ Causal-Set Action Check:** $N=16$, $N_1=32$, $N_2=0$, $N_3=24$, $N_4=0$, $S_{\mathrm{BD}}^{(4)}(B_4) = -400$.
- **`iters_m1 = 1`:**
  - `mode = 0` (pos): `fnv64 = 0xd34341eacf1c9325`, `dot_sum_all_8192 = +245760`, `tile0_dot = +22`, `warp0_dot = +912`, `t0_b0 = 0xa2`, `t0_b32 = 0xa2`
  - `mode = 1` (sign-inv): `fnv64 = 0xc76016fa75cfb325`, `dot_sum_all_8192 = -245760`, `tile0_dot = -22`, `warp0_dot = -912`, `t0_b0 = 0xa2`, `t0_b32 = 0x2a`
  - `mode = 2` (zero): `fnv64 = 0x9386ef1d4bb22325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`, `t0_b0 = 0x00`, `t0_b32 = 0x00`
- **`iters_m1 = 15`:**
  - `mode = 0` (pos): `fnv64 = 0xf746d4ee3e775325`, `dot_sum_all_8192 = +245760`, `tile0_dot = +22`, `warp0_dot = +912`
  - `mode = 1` (sign-inv): `fnv64 = 0xeea4972ce8192325`, `dot_sum_all_8192 = -245760`, `tile0_dot = -22`, `warp0_dot = -912`
  - `mode = 2` (zero): `fnv64 = 0x0787d42eea122325`, `dot_sum_all_8192 = 0`, `tile0_dot = 0`, `warp0_dot = 0`
