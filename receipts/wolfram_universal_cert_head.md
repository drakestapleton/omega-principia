# Wolfram MCP `math-check` Receipt: Universal 17-Model Certified Vocabulary-Head Zoo (`oz_universal_cert_head`)

- **Date:** 2026-11-29
- **Tool:** `wolfram:WolframLanguageEvaluator`
- **Status:** `PASS`

## Check 1: Exact Reduced Higham $\gamma_D$ Fractions & Sub-Gaussian / Byte-Size Tables Across All 7 Zoo Dimensions

**Query:**
```wolfram
Module[{u = 2^-24, dims = {384, 2048, 2560, 3072, 3584, 4096, 5120}},
  {
    "gamma_D_exact" -> Table[d -> (d*u)/(1 - d*u), {d, dims}],
    "gamma_D_N" -> Table[d -> N[(d*u)/(1 - d*u), 6], {d, dims}]
  }
]
```

**Verbatim Output:**
```
{"gamma_D_exact" -> {384 -> 3/131069, 2048 -> 1/8191, 2560 -> 5/32763, 3072 -> 3/16381, 3584 -> 7/32761, 4096 -> 1/4095, 5120 -> 5/16379},
 "gamma_D_N" -> {384 -> 0.0000228887, 2048 -> 0.000122085, 2560 -> 0.000152611, 3072 -> 0.000183139, 3584 -> 0.000213669, 4096 -> 0.000244200, 5120 -> 0.000305269}}
```

**Selected Certified `int6` Head Sizes & Savings vs BF16 (Verbatim Wolfram Output):**
- `Qwen3.8-27B` (`248320 x 5120`, `G=128`): `bf16 = 2.5428 GB`, `int6 = 0.9754 GB` (`-61.64%`), $\rho_{\text{th}} = 0.07158$
- `Qwen3.6-35B-A3B` (`248320 x 2048`, `G=128`): `bf16 = 1.0171 GB`, `int6 = 0.3914 GB` (`-61.52%`), $\rho_{\text{th}} = 0.1132$
- `omega-llm-15.8m-om2` / `golden` (`4096 x 384`, `G=64`): `bf16 = 0.003146 GB`, `int6 = 0.001262 GB` (`-59.90%`), $\rho_{\text{th}} = 0.2166$
- `SmolLM2-1.7B` (`49152 x 2048`, `G=128`): `bf16 = 0.2013 GB`, `int6 = 0.07746 GB` (`-61.52%`), $\rho_{\text{th}} = 0.1060$
- `Llama-3.2-3B` (`128256 x 3072`, `G=128`): `bf16 = 0.7880 GB`, `int6 = 0.3027 GB` (`-61.59%`), $\rho_{\text{th}} = 0.09005$
- `Qwen3-4B-2507` (`151936 x 2560`, `G=128`): `bf16 = 0.7779 GB`, `int6 = 0.2990 GB` (`-61.56%`), $\rho_{\text{th}} = 0.09931$
- `Qwen3-8B` (`151936 x 4096`, `G=128`): `bf16 = 1.2447 GB`, `int6 = 0.4777 GB` (`-61.62%`), $\rho_{\text{th}} = 0.07851$
- `Qwen2.5-7B` / `DeepSeek-R1-Distill-Qwen-7B` (`152064 x 3584`, `G=128`): `bf16 = 1.0900 GB`, `int6 = 0.4185 GB` (`-61.61%`), $\rho_{\text{th}} = 0.08394$
- `Meta-Llama-3.1-8B` / `3-8B` (`128256 x 4096`, `G=128`): `bf16 = 1.0507 GB`, `int6 = 0.4032 GB` (`-61.62%`), $\rho_{\text{th}} = 0.07798$
- `Mistral-7B-v0.3` (`32768 x 4096`, `G=128`): `bf16 = 0.2684 GB`, `int6 = 0.1030 GB` (`-61.62%`), $\rho_{\text{th}} = 0.07359$
- `OLMo-2-1124-7B` (`100352 x 4096`, `G=128`): `bf16 = 0.8221 GB` (`1.6442 GB` FP32), `int6 = 0.3155 GB` (`-61.62%` vs BF16), $\rho_{\text{th}} = 0.07721$
- `Granite-3.3-8B` (`49152 x 4096`, `G=128`): `bf16 = 0.4027 GB`, `int6 = 0.1545 GB` (`-61.62%`), $\rho_{\text{th}} = 0.07492$
- `Falcon3-7B` (`131072 x 3072`, `G=128`): `bf16 = 0.8053 GB`, `int6 = 0.3093 GB` (`-61.59%`), $\rho_{\text{th}} = 0.09013$
- `SmolLM3-3B` (`128256 x 2048`, `G=128`): `bf16 = 0.5253 GB`, `int6 = 0.2021 GB` (`-61.52%`), $\rho_{\text{th}} = 0.1103$

## Check 2: 17-Model Sub-Gaussian Scaling Law Correlation & Q36 MoE-MTP Metrics

**Query:**
```wolfram
Module[{
    rhoMeas = {0.0778, 0.1178, 0.2350, 0.2429, 0.0943, 0.0958, 0.1426, 0.0847, 0.0956, 0.0856, 0.0858, 0.0829, 0.0783, 0.0852, 0.0744, 0.1004, 0.1281},
    rhoTh   = {0.0716, 0.1132, 0.2166, 0.2166, 0.1060, 0.0900, 0.0993, 0.0785, 0.0839, 0.0839, 0.0780, 0.0780, 0.0736, 0.0772, 0.0749, 0.0901, 0.1103}
  },
  {
    "pearson_r_17models" -> N[Correlation[rhoMeas, rhoTh], 5],
    "r_squared_17models" -> N[Correlation[rhoMeas, rhoTh]^2, 5],
    "mean_ratio_meas_over_th" -> N[Mean[rhoMeas / rhoTh], 4],
    "min_ratio" -> N[Min[rhoMeas / rhoTh], 4],
    "max_ratio" -> N[Max[rhoMeas / rhoTh], 4],
    "total_certified_positions" -> 280 + 122 + 15*128,
    "q36_int6_savings_pct" -> N[100*(1 - 391352320 / 1017118720), 4],
    "q36_mtp_bf16_pct" -> N[100*85/120, 4],
    "q36_mtp_i4_pct" -> N[100*87/120, 4],
    "q36_mtp_i4_eq_bf16_pct" -> N[100*115/120, 4]
  }
]
```

**Verbatim Output:**
```
{"pearson_r_17models" -> 0.97738, "r_squared_17models" -> 0.95527, "mean_ratio_meas_over_th" -> 1.092, "min_ratio" -> 0.8896, "max_ratio" -> 1.436, "total_certified_positions" -> 2322, "q36_int6_savings_pct" -> 61.52, "q36_mtp_bf16_pct" -> 70.83, "q36_mtp_i4_pct" -> 72.50, "q36_mtp_i4_eq_bf16_pct" -> 95.83}
```
