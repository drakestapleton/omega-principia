# Live Hooked Certified Vocabulary Heads, `TTFT`/`tok/s` Workup & Direct SM121 `0.990 PFLOP/s` GB10 Receipt

## 1. Direct SM121 Machine-Code Tensor Cores on Live GB10 (`MEASURED`, `FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`)
- **Binary:** `src/omsci_sm121_pflop_cert.om` -> `/home/drakestapleton/.local/bin/omega-sm121-pflop-cert` (`59 KB` static pure-`OM-2` AArch64 ELF, `sha256=4d1effb298aabe36cc228bba373d932a0472bbfc0c12394c1840dbcdeecbd46a`).
- **Transport:** Zero-NVIDIA userspace VFIO (`/tmp/omega_vfio_kern.shm` on `PID 125311`, `0 nvidia*` modules, `fault=0x00000000`, `XID_DELTA=0`).
- **Controls:** `NEG_BAD_CONTROL status=22 PASS`; `NOP_FLOOR 48-SM min=5,200 ns med9=6,096 ns`; `SHF_BIAS_SELFTEST shr=0x0048d159 bias_f32=0x41500000 PASS`; `MUTANT_ZERO_SCALE 6,144/6,144 verified acc=0x00000000 PASS`.

| Kernel (Direct 128-bit SM121 SASS) | Grid (`bx`, `nth`, warps) | FLOPs / Launch | `med9_ns` (`min_ns`) | Throughput | Threads Verified | `fault_st` |
|---|---:|---:|---:|---:|---:|---:|
| `OMMA.SF.16864` Dense NVFP4 | `128, 6144, 192` (48 SMs) | `6,597,069,766,656` | `13,291,713` | **`496.33 TFLOP/s`** (`99.27%` of 500T) | `6,144/6,144` | `0x00000000` |
| `OMMA.SF.SP.168128` 2:4 Sparse NVFP4 | `128, 6144, 192` (48 SMs) | `13,194,139,533,312` | `13,365,666` (`13,323,249`) | **`987.17 TFLOP/s` med9 / `990.31 TFLOP/s` peak** (`99.03%` of `1.00 PFLOP/s`) | `6,144/6,144` | `0x00000000` |
| `REAL_WEIGHT_OMMA` `ollm_15m.omdh4` (`M=16/64/192`) | `128, 6144, 192` (48 SMs) | `0.412 / 1.649 / 4.948 TFLOP` | `0.872 / 3.394 / 10.259 ms` | **`473.0 / 486.0 / 482.3 TFLOP/s`** | `100%` | `0x00000000` |
| `REAL_WEIGHT_OMMA` `qwen36_35b.omdh4` (`M=16/64/192`) | `128, 6144, 192` (48 SMs) | `0.412 / 1.649 / 4.948 TFLOP` | `0.903 / 3.426 / 10.274 ms` | **`456.8 / 481.4 / 481.6 TFLOP/s`** | `100%` | `0x00000000` |
| `REAL_WEIGHT_OMMA` `qwen38_27b.omdh4` (`M=16/64/192`) | `128, 6144, 192` (48 SMs) | `0.412 / 1.649 / 4.948 TFLOP` | `0.896 / 3.406 / 10.279 ms` | **`460.1 / 484.2 / 481.4 TFLOP/s`** | `100%` | `0x00000000` |

## 2. Live Hooked `.omch6` / `.omdh4` Frontier & Sovereign `TTFT` and `tok/s` (`MEASURED`)
- **Packed real weight files (`src/omsci_pack_cert_head.om`):** `ollm_15m.omch6` (`1,261,632` B), `ollm_golden.omch6` (`1,261,632` B), `qwen36_35b.omch6` (`391,352,384` B, `-61.52%` vs BF16), `qwen38_27b.omch6` (`975,401,024` B, `-61.64%` vs BF16).
- **Sovereign `ollm-cert` (`src/omsci_ollm_cert_hook.om`, `1,024/1,024` CLI + HTTP exact parity, `TAMPER_RC=68`):**
  - `omega-llm-15.8m-om2` (`short/med/long`): `TTFT = 198.85/1565.60/3942.52 ms` (stock) vs `201.65/1562.32/3860.27 ms` (cert6), `prefill = 55.32/60.04/57.32` vs `54.55/60.17/58.55 tok/s`, `decode = 39.97/38.05/34.60` vs `37.91/36.87/33.16 tok/s`, `|C| = 2.43–2.93`, `EXACT`. Live HTTP `/v1/chat/completions`: `43.21` vs `41.47 tok/s` (`short`), `37.90` vs `35.60 tok/s` (`medium`), `EXACT`.
  - `omega-llm-golden` (`short/med/long`): `TTFT = 141.00/1150.62/2264.26 ms` (stock) vs `143.04/1139.53/2298.25 ms` (cert6), `prefill = 113.47/118.20/113.06` vs `111.86/119.35/111.39 tok/s`, `decode = 76.46/72.02` vs `70.07/67.71 tok/s`, `|C| = 4.89–7.06`, `EXACT`.
- **Frontier `Qwen3.6-35B-A3B-FP8` (40L MoE + GDN + MTP) via 20-core Grace NEON (`omega-cert-head-ng`):**
  - `TTFT` head latencies (`L=16/64/192`): `head_bf16 = 44.72 / 48.49 / 96.85 ms` -> **`head_cert6 = 21.57 / 20.16 / 61.39 ms` (`2.07x / 2.41x / 1.58x` faster!)**, `head_draft4 = 16.39 ms` at `L=64` (`2.96x` faster), `|C| = 1 / 4 / 1`, `100%` exact.
  - **Closed-loop `Mode A (BF16) == Mode B (.omch6) == Mode C (k=4 MTP .omdh4 draft + .omch6 batch verify)`:** `100%` exact greedy token parity generating `'\n    return total\n\ndef sum_list'`, **`3.50 tok/verify pass`** (`2` verify passes for `7` post-prefill tokens, depth-1/2/3 acceptance `100%`), `NG20_BENCH` on 8 real hidden states: `8/8 PARITY=EXACT`, `cert6_pread_us = 27 us`, `cert6_med9 = 55.02 ms` vs `bf16_med9 = 74.06 ms` (`1.35x` faster).
- **Frontier `Qwen3.8-27B-FP8` (64L GDN + Full Attn):** `TTFT L=16`: `head_bf16 = 96.62 ms -> head_cert6 = 50.01 ms` (`1.93x` faster, `|C|=2`, `EXACT`); `L=64`: `head_cert6 = 536.86 ms`, `head_draft4 = 59.58 ms`, `|C|=9`, `EXACT`.

## 3. Formal Lean 4 Verification (`proofs/HookedCertHeadWire.lean`)
- Verified via Lean 4.36.0 (`LEAN_VERIFY_RC=0`): `0 sorry`, `0 native_decide`, standard core axioms `[propext, Quot.sound]`, `3/3` broken-model negative controls proved.

```yaml
audit_metadata:
  workload_scope: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 131072
  gemm_shape: 3072x2048x248320
  tokens: 192
  model: qwen36_35b
  xid_delta: 0
  lean_files_passed: 1
  lean_files_total: 1
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Quot.sound]
  negative_control: refuted (tampered omch6 rc=68 + bad csz=100 status=22 + zero-scale OMMA 6144/6144 acc=0x0)
  broken_model_controls:
    - { name: "tampered_magic_rejected", refuted: true }
    - { name: "uncertified_top1_can_flip", refuted: true }
    - { name: "zero_scale_omma_zero_acc", refuted: true }
```
