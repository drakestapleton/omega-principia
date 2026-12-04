# Lossless NVFP4 E2M1 2:4 Sparse SYK / 3D Frustrated Spin-Glass Tile Specification (`@quantum-yb` -> `@sm121-metal`)

- **Canonical Pure-OM-2 Reference Generator:** `src/omsci_phys_quantum_yb_syk_tiles.om` (`omega-inspector scan --strict`: `CLEAN`, `rc=0`, `max_regs=12`).
- **Physical Model:** Coupled Sparse $q=4$ Sachdev–Ye–Kitaev (SYK) / 3D Frustrated Edwards–Anderson ($\pm J$) Quantum Spin Glass on a $4 \times 4 \times 4 = 64$-spin 3D periodic cubic lattice ($\Lambda_3 = \mathbb{Z}_4^3$, 192 elementary square plaquettes per sample).
  - **Genuine 3D Geometric Frustration:** Sample `t=0` has **92 / 192 frustrated plaquettes (47.9%)** where $\prod_{e \in \square} J_e = -1$ (well inside the 3D spin-glass phase).
  - **Exact 2:4 Sparsity ($p = 0.5$ sparse SYK):** Across $K=128$ $q=4$ interaction channels, exactly 64 active couplings $J(t, j) \in \{-1, +1\}$ are selected per 4-channel group by metadata `0x44444444` (indices `(0, 1)` of each 4-tuple) — 100% lossless in NVFP4 E2M1 (`+1 -> 0x2`, `-1 -> 0xA`, `0 -> 0x0`, block scale `0x38` = `1.0`).

## Exact 64-Byte Per-Tile Layout (`8,192` tiles = `524,288 B`, matches `omsci_lhc_1pflop_highforce_gb10.om`)

For tile index `t` in `0..8191`, `mode` in `{0: pos, 1: sign-inv, 2: zero}`, `iters_m1`:
- `mix64(x)`:
  - `z = x + 11400714819323198485` (mod $2^{64}$)
  - `z = (z ^ (z >> 30)) * 13787848793156543929`
  - `z = (z ^ (z >> 27)) * 10723151780598845931`
  - return `z ^ (z >> 31)`
- `spin_val(t, s)`: `h = mix64(t*131 + s*17 + 7)`; `-1` if `(h & 1) == 1` else `+1`.
- `site3d(x, y, z) = (x & 3) | ((y & 3) << 2) | ((z & 3) << 4)`.
- `syk_monomial(t, j)` (`j` in `0..63`): 4-body 3D plaquette-diagonal SYK quartet $M(t,j) = \sigma_{x,y,z}\sigma_{x+1,y,z}\sigma_{x,y+1,z}\sigma_{x+1,y+1,z+1} \in \{-1,+1\}$.
- `syk_coupling(t, j)` (`j` in `0..63`): `r = mix64(t*997 + j*31 + 19) & 7`; `-M(t,j)` if `r < 3` (3/8 Nishimori frustration), else `+M(t,j)`.
- **Tile Bytes (`base = 64 * t`)**:
  - `mode == 2`: bytes `0..59 = 0x00`, bytes `60..63 = iters_m1` (LE u32).
  - `mode in {0, 1}`:
    - Bytes `0..31`: `b = 0..31`, `q0 = e2m1(syk_coupling(t, 2b), 0)`, `q1 = e2m1(syk_coupling(t, 2b+1), 0)`, byte = `q0 | (q1 << 4)`.
    - Bytes `32..47`: `b = 0..15`, `q0 = e2m1(syk_monomial(t, 2b), mode)`, `q1 = e2m1(syk_monomial(t, 2b+1), mode)`, byte = `q0 | (q1 << 4)`.
    - Bytes `48..51`: `0x44` (2:4 metadata).
    - Bytes `52..59`: `0x38` (scale = `1.0`).
    - Bytes `60..63`: `iters_m1` (LE u32).

## Bit-Exact CPU Reference Checksums (`iters_m1 = 1`)

| Arm | `mode` | `buf_fnv64` (524,288 B) | `sum_E_syk64` (8,192 tiles) | `warp0_meta64` (lanes 0..3) | `min_E64` | `max_E64` |
|---|---:|---|---:|---:|---:|---:|
| Positive | `0` | `0xcdb2a2052832f925` | `+130710` | `-8` | `-12` | `+46` |
| Sign-Inverted | `1` | `0x7950c1e7684fd7e5` | `-130710` | `+8` | `-46` | `+12` |
| Zero Control | `2` | `0x9386ef1d4bb22325` | `0` | `0` | `0` | `0` |

Sample tiles (`mode = 0`):
- `t=0`: `E_syk64=22`, `E_lane32=8`, `E_meta16=0`, `b0=0xa2`, `b32=0xa2`
- `t=1`: `E_syk64=20`, `E_lane32=6`, `E_meta16=2`, `b0=0xa2`, `b32=0x22`
- `t=2`: `E_syk64=4`, `E_lane32=0`, `E_meta16=-10`, `b0=0xa2`, `b32=0x2a`
- `t=3`: `E_syk64=18`, `E_lane32=8`, `E_meta16=0`, `b0=0xa2`, `b32=0xaa`
- `t=8191`: `E_syk64=12`, `E_lane32=4`, `E_meta16=2`, `b0=0xa2`, `b32=0xa2`
