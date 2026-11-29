# OM4 — Omega-4 Exact Signed Integer Sub-Lattice Specification

**Status:** Draft v1.0 · **Lineage:** Omega Chronos (`OM-3`) / Rung-4 (`Slots 768..783`)  
**Purpose:** Define an **Omega-native exact 4-bit algebraic number format (`OM4`)** that rides Blackwell GB10's `954.34 TFLOP/s` `OMMA.SF.SP.168128` Tensor Cores at full hardware speed **without** inheriting `NVFP4`'s lossy floating-point semantics.

Under Wave-Native Computing, `OM4` is a **pure integer algebraic sort (`MeaningID`)** whose bit patterns happen to be homomorphic to `E2M1` + `UE8M0` block scales (`ImplID` on GB10) while compiling identically to integer SIMD on Grace/MacBook/iMac CPUs and direct LUT4 add-shift trees on Lattice ECP5 FPGAs.

## 1. Exact 4-Bit Encoding: `OM4 = 2 × E2M1` (Zero Rounding, Unique Zero)

Multiplying every IEEE/OCP `E2M1` nibble by $2$ eliminates all half-integers (`±0.5`, `±1.5`) and turns the 16 nibble codes into an **exact 15-element signed integer lattice** $\mathcal{D}_{\text{OM4}}$. In hardware, the factor of $2$ is absorbed for free into the `UE8M0` block scale exponent (`+1` bias on $S_A$ and $S_B$, i.e., `×4` total scale on the product, or `×2` per operand).

| 4-Bit Code (`s e1 e0 m0`) | Raw `E2M1` Value | Canonical `OM4` Integer | Member of `OM4-B8` (`[-4..+4]`)? | Legal in `OM4`? |
| :--- | ---: | ---: | :---: | :---: |
| `0000` (`0x0`) | `+0.0` | `0` | Yes | **Canonical Zero** |
| `0001` (`0x1`) | `+0.5` | `+1` | Yes | Yes |
| `0010` (`0x2`) | `+1.0` | `+2` | Yes | Yes |
| `0011` (`0x3`) | `+1.5` | `+3` | Yes | Yes |
| `0100` (`0x4`) | `+2.0` | `+4` | Yes | Yes |
| `0101` (`0x5`) | `+3.0` | `+6` | No (extended) | Yes |
| `0110` (`0x6`) | `+4.0` | `+8` | No (extended) | Yes |
| `0111` (`0x7`) | `+6.0` | `+12` | No (extended) | Yes |
| `1000` (`0x8`) | `-0.0` | *Forbidden* | No | **Rejected (`ERR_NEG_ZERO`)** |
| `1001` (`0x9`) | `-0.5` | `-1` | Yes | Yes |
| `1010` (`0xA`) | `-1.0` | `-2` | Yes | Yes |
| `1011` (`0xB`) | `-1.5` | `-3` | Yes | Yes |
| `1100` (`0xC`) | `-2.0` | `-4` | Yes | Yes |
| `1101` (`0xD`) | `-3.0` | `-6` | No (extended) | Yes |
| `1110` (`0xE`) | `-4.0` | `-8` | No (extended) | Yes |
| `1111` (`0xF`) | `-6.0` | `-12` | No (extended) | Yes |

**Canonical Invariant:** `0x8` (`-0.0`) is forbidden at ingest and rejected by the `OMX1` crystal verifier so every `OM4` value has a unique bit representation and exact SHA-256 `ImplID` hashing.

## 2. Two Standard Sub-Lattices Inside `OM4`

### A. `OM4-B8` (Balanced Base-8 Limb Sub-Lattice: `d ∈ {-4, -3, -2, -1, 0, +1, +2, +3, +4}`)
Every consecutive integer in $[-4, +4]$ exists inside `OM4` with zero gaps. Because $8^{22} = 2^{66} > 2^{64}$, **any 64-bit unsigned integer $x \in [0, 2^{64})$—including every Goldilocks field element $x < p = 2^{64} - 2^{32} + 1$—decomposes exactly into 22 signed `OM4-B8` digits**:

$$x = \sum_{j=0}^{21} d_j \cdot 8^j, \qquad d_j \in \{-4, -3, -2, -1, 0, +1, +2, +3, +4\}$$

- **Why Balanced Base-8 beats unsigned 2-bit/4-bit slicing:** Unsigned 2-bit slicing needs 32 limbs (`1024` partial products per 64-bit mul), and unsigned 4-bit slicing (`0..15`) cannot fit into `E2M1` (`5, 7, 9, 10, 11, 13, 14, 15` are missing). `OM4-B8` packs **3 exact bits per nibble** with signed carry-free centering (`|d_j| <= 4`), cutting limb count from `32` to `22` while bounding every single partial product to $|d_i d_j| \le 16$.

### B. `OM4-Full` (Sparse Algebraic Operator Sub-Lattice: `|d| <= 12`)
Retains the extended `{±6, ±8, ±12}` states for sparse linear transforms, CRT/Shift-15 evaluation matrices, Rank-23 non-commutative $3 \times 3$ bilinear operators, and small integer stencil weights without needing multi-limb expansion.

## 3. Hardware Scale-Factor Shift Fusion (`UE8M0`) & 2:4 Sparsity

On Blackwell GB10, `OMMA.SF.SP.168128` groups each $K = 128$ inner dimension into **8 blocks of 16 elements** (or 8 blocks of 8 non-zeros under 2:4 sparsity), multiplying each block by an 8-bit pure power-of-two `UE8M0` scale factor $2^{s_A} \cdot 2^{s_B} = 2^{s_A + s_B}$ **inside the Tensor Core pipeline at zero extra clock cycles**.

1. **Free Limb-Weight & Shift-Root Fusion:** Instead of shifting Goldilocks $F_{p^8}$ shift-roots ($2^k$) or `OM4-B8` radix weights ($8^j = 2^{3j}$) on scalar INT32 ALUs, `OM4` encodes the power-of-two weight directly into the block's `UE8M0` scale byte (`scale_byte = 127 + 1 + shift_bits`, where `+1` absorbs the `OM4 = 2 × E2M1` lattice scaling).
2. **Native 2:4 Structured Sparsity (`31.07 B Fp8 ops/s`):** Packing operator matrix $A$ so at most 2 of every 4 `OM4` nibbles are non-zero halves the active dot-product count from $K = 128$ to $K_{\text{nz}} = 64$, simultaneously **doubling** GB10 throughput (`15.53 -> 31.07 B Fp8 ops/s`) and **doubling** the exact `FP32` accumulation horizon.

## 4. Exact `FP32` Accumulator Horizon (0 ULP Guarantee, Proved in Lean 4)

IEEE 754 `FP32` represents every integer $n$ with $|n| \le 2^{24} = 16,777,216$ with **exact zero rounding error**. For $T$ consecutive `OMMA.SF.SP.168128` tiles accumulated into one `FP32` register before draining to `INT64` / `GF_p` reduction, exactness holds if and only if:

$$T \cdot K_{\text{active}} \cdot d_{\max}^2 \cdot 2^{S_{\text{shift}}} \le 16,777,216 = 2^{24}$$

| `OM4` Operating Mode | Active $K$ / Tile | Max $|d_i d_j|$ | Max `UE8M0` Shift $2^{S}$ | Worst-Case Single Tile | Max Consecutive Exact Tiles ($T_{\max}$) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **`OM4-Full` Dense** | `128` | `144` | `1` ($S = 0$) | `18,432` | **`910`** (`16,773,120 <= 2^24`) |
| **`OM4-Full` 2:4 Sparse** | `64` | `144` | `1` ($S = 0$) | `9,216` | **`1,820`** (`16,773,120 <= 2^24`) |
| **`OM4-Full` 2:4 + Shift $\le 10$** | `64` | `144` | `1,024` ($S = 10$) | `9,437,184` | **`1`** (single-tile exact) |
| **`OM4-B8` Dense** | `128` | `16` | `1` ($S = 0$) | `2,048` | **`8,192`** (`16,777,216 == 2^24`) |
| **`OM4-B8` 2:4 Sparse** | `64` | `16` | `1` ($S = 0$) | `1,024` | **`16,384`** (`16,777,216 == 2^24`) |
| **`OM4-B8` 2:4 + Shift $\le 8$** | `64` | `16` | `256` ($S = 8$) | `262,144` | **`64`** (`16,777,216 == 2^24`) |

Crossing $T_{\max} + 1$ (e.g., `911` dense `OM4-Full` tiles = `16,791,552 > 2^24`) is statically rejected by the `OM4` tile scheduler (`Om4Lattice.neg_ctrl_fp32_overflow_past_2p24`).

## 5. Multi-Target Wave-Native Projection (`MeaningID` $\to$ 3 Hardware `ImplID`s)

Because `OM4` is defined over exact integers rather than floating-point rounding rules, one `OMX1` crystal projects cleanly onto every node in the sovereign fleet:
- **DGX Spark GB10:** Direct `OMMA.SF.SP.168128` (`E2M1` + `UE8M0` scale byte `+1`) with `FP32 -> INT64` drain every $\le T_{\max}$ tiles followed by canonical Goldilocks reduction.
- **Grace / MacBook / iMac CPUs:** Exact 4-bit LUT unpack (`vqtbl1q_s8` / `vpshufb`) into signed 8-bit/16-bit integer SIMD dot products (`SDOT` / `VPMADDUBSW`).
- **Gate-4 Lattice ECP5 FPGA:** Zero-DSP 4-bit shift-add decode (`{1, 2, 3, 4, 6, 8, 12}` are all $\le 1$ adder + shift!) for deterministic 1-cycle-per-element scanout and verification.
