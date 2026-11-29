# Wolfram Verification Receipt — Live Hooked Certified Vocabulary Heads & Direct SM121 `1.00 PFLOP/s` Tensor Cores

- **Tool:** `wolfram:WolframLanguageEvaluator` (2026-11-29)

| Metric | Exact Expression | Verified Value |
|---|---|---|
| Dense NVFP4 `OMMA.SF.16864` total FLOPs (48 SMs, 192 warps, 32768 iters × 64) | `192 * 32768 * 64 * 16384` | `6,597,069,766,656` FLOPs |
| Dense NVFP4 measured throughput (`med9_ns = 13,291,713`) | `6597069766656 / 13291713` GFLOP/s | `496.330 TFLOP/s` (`99.27%` of `500 TFLOP/s`) |
| 2:4 Sparse NVFP4 `OMMA.SF.SP.168128` total FLOPs (48 SMs, 192 warps) | `192 * 32768 * 64 * 32768` | `13,194,139,533,312` FLOPs |
| 2:4 Sparse NVFP4 measured throughput (`med9_ns = 13,365,666`, `min_ns = 13,323,249`) | `13194139533312 / dt_ns` GFLOP/s | `987.167 TFLOP/s` med9 (`98.72%`), `990.309 TFLOP/s` peak (`99.03%` of `1.00 PFLOP/s`) |
| Packed `OMCH6W01` byte counts (`ollm_15m`, `qwen36_35b`, `qwen38_27b`) | `64 + V*(3D/4 + 2D/G + 8)` | `1,261,632` B; `391,352,384` B (`-61.52%`); `975,401,024` B (`-61.64%`) |
| Live hooked `.omch6` head speedups (20-core Grace NEON vs BF16) | `44.72/21.57`, `48.49/20.16`, `48.49/16.39`, `96.62/50.01`, `74056/55017` | `2.07x` (Q36 L=16), `2.41x` (Q36 L=64), `2.96x` (Q36 `.omdh4`), `1.93x` (Q38 L=16), `1.35x` (Q36 NG20 med9) |
| IEEE-754 `u6` bias identity `∀ u ∈ 0..63, (8388608+u)-8388640 = u-32` | `AllTrue[Range[0,63], ...]` | `True` (`64/64` exact) |
