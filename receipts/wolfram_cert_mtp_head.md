# Wolfram MCP `math-check` Receipt: Certified Vocabulary Heads & Asymmetric MTP (`oz_cert_mtp_head`)

- **Date:** 2026-11-29
- **Tool:** `wolfram:WolframLanguageEvaluator` (hosted Wolfram Language kernel)
- **Status:** `PASS` (all derived constants, byte sizes, Wilson intervals, sub-Gaussian ratios, and bandwidth ceilings verified symbolically/numerically in Wolfram Language)

## Check 1: Higham $\gamma_{5120}$ and Head Byte Sizes (`V = 248320, D = 5120`)

**Query:**
```wolfram
Module[{n = 5120, u = 2^-24, V = 248320, D = 5120, gn, bf16B, i8rowB, i8rowMetaB, i8g128B, i4g128B},
  gn = (n*u)/(1 - n*u);
  bf16B = V*D*2;
  i8rowB = V*D*1 + V*4;
  i8rowMetaB = V*D*1 + V*4*2;
  i8g128B = V*D*1 + V*(D/128)*4;
  i4g128B = V*(D/2) + V*(D/128)*2;
  {
    "gamma_n_exact" -> gn,
    "gamma_n_N" -> N[gn, 8],
    "bf16_GB" -> N[bf16B/10^9, 6],
    "i8row_scale_GB" -> N[i8rowB/10^9, 6],
    "i8row_scale_err_GB" -> N[i8rowMetaB/10^9, 6],
    "i8row_ratio" -> N[i8rowMetaB/bf16B, 5],
    "i8g128_f32scale_GB" -> N[i8g128B/10^9, 6],
    "i4g128_bf16scale_GB" -> N[i4g128B/10^9, 6]
  }
]
```

**Verbatim Output:**
```
{"gamma_n_exact" -> 5/16379, "gamma_n_N" -> 0.00030526894, "bf16_GB" -> 2.54280, "i8row_scale_GB" -> 1.27239, "i8row_scale_err_GB" -> 1.27338, "i8row_ratio" -> 0.50078, "i8g128_f32scale_GB" -> 1.31113, "i4g128_bf16scale_GB" -> 0.655565}
```

## Check 2: Sub-Gaussian Concentration Ratio & `int8..int4` g128 Head Sizes

**Query:**
```wolfram
Module[{V = 248320, D = 5120, subGaussRatio, bitsList = {8, 7, 6, 5, 4}},
  subGaussRatio = Sqrt[2*Log[2*V]] / Sqrt[D];
  {
    "subGaussian_tail_ratio" -> N[subGaussRatio, 5],
    "looseness_factor_1_over_ratio" -> N[1/subGaussRatio, 4],
    "g128_head_GB_by_bits" -> Table[
      b -> N[(V*D*(b/8) + V*(D/128)*2 + V*8)/10^9, 5],
      {b, bitsList}
    ]
  }
]
```

**Verbatim Output:**
```
{"subGaussian_tail_ratio" -> 0.071577, "looseness_factor_1_over_ratio" -> 13.97, "g128_head_GB_by_bits" -> {8 -> 1.2933, 7 -> 1.1343, 6 -> 0.97540, 5 -> 0.81648, 4 -> 0.65755}}
```

## Check 3: Acceptance Rates, Wilson 95% CI, and Chained Ratios

**Query:**
```wolfram
Module[{
    lhD1 = 183/255, codD1 = 22/23, totD1 = 205/278, i4D1 = 204/278,
    c2 = 127/200, c3 = 75/127, c4 = 42/75,
    bf16GB = 248320*5120*2/10^9,
    i8GB = (248320*5120*1 + 248320*8)/10^9,
    i4GB = (248320*2560 + 248320*40*2)/10^9,
    wilson
  },
  wilson[k_, n_] := Module[{p = k/n, z = 1.959963984540054, denom, center, rad},
    denom = 1 + z^2/n;
    center = (p + z^2/(2*n))/denom;
    rad = (z/denom)*Sqrt[p*(1 - p)/n + z^2/(4*n^2)];
    {N[center - rad, 4], N[center + rad, 4]}
  ];
  {
    "lh_d1_pct" -> N[100*lhD1, 4],
    "cod_d1_pct" -> N[100*codD1, 4],
    "tot_d1_pct" -> N[100*totD1, 4],
    "i4_d1_pct" -> N[100*i4D1, 4],
    "tot_d1_wilson95" -> wilson[205, 278],
    "cond_d2_pct" -> N[100*c2, 4],
    "cond_d3_pct" -> N[100*c3, 4],
    "cond_d4_pct" -> N[100*c4, 4],
    "i8_savings_pct" -> N[100*(1 - i8GB/bf16GB), 4],
    "i4_savings_pct" -> N[100*(1 - i4GB/bf16GB), 4],
    "i4_vs_exact_lh_k4_ratio" -> N[2.361111111111111/2.4056603773584904, 4],
    "spark_64L_speedup_vs_ref" -> N[749/113.5, 3]
  }
]
```

**Verbatim Output:**
```
{"lh_d1_pct" -> 71.76, "cod_d1_pct" -> 95.65, "tot_d1_pct" -> 73.74, "i4_d1_pct" -> 73.38, "tot_d1_wilson95" -> {0.6827, 0.7856}, "cond_d2_pct" -> 63.50, "cond_d3_pct" -> 59.06, "cond_d4_pct" -> 56.00, "i8_savings_pct" -> 49.92, "i4_savings_pct" -> 74.22, "i4_vs_exact_lh_k4_ratio" -> 0.9815, "spark_64L_speedup_vs_ref" -> 6.60}
```

## Check 4: Asymmetric `int6-g128` Verify + `int4-g128` Draft Bandwidth Model (`DERIVED`)

**Query:**
```wolfram
Module[{
    V = 248320, D = 5120, bw = 273.0,
    bf16Head = 248320*5120*2/10^9,
    i8RowHead = (248320*5120*1 + 248320*8)/10^9,
    i6G128Head = (248320*5120*(6/8) + 248320*40*2 + 248320*8)/10^9,
    i6RescoreMeanGB = (12.20*5120*2)/10^9,
    i6RescoreMaxGB = (137*5120*2)/10^9,
    i4DraftHead = (248320*2560 + 248320*40*2)/10^9,
    mtpLayer = 0.456,
    bodyFP8 = 27.5,
    tppI4 = 2.361111111111111,
    baseGB, asymI6I4GB
  },
  baseGB = bodyFP8 + bf16Head;
  asymI6I4GB = (bodyFP8 + i6G128Head + i6RescoreMeanGB + 4*(mtpLayer + i4DraftHead)) / tppI4;
  {
    "i6_GB" -> N[i6G128Head, 5],
    "i6_savings_vs_bf16_pct" -> N[100*(1 - i6G128Head/bf16Head), 4],
    "i6_savings_vs_i8row_pct" -> N[100*(1 - i6G128Head/i8RowHead), 4],
    "i6_rescore_mean_KB" -> N[i6RescoreMeanGB*10^6, 4],
    "i6_rescore_max_MB" -> N[i6RescoreMaxGB*10^3, 4],
    "asym_i6verify_i4draft_GB_per_tok" -> N[asymI6I4GB, 5],
    "asym_speedup_vs_base" -> N[baseGB/asymI6I4GB, 4],
    "asym_tok_s_at_273GBs" -> N[bw/asymI6I4GB, 4]
  }
]
```

**Verbatim Output:**
```
{"i6_GB" -> 0.97540, "i6_savings_vs_bf16_pct" -> 61.64, "i6_savings_vs_i8row_pct" -> 23.40, "i6_rescore_mean_KB" -> 124.9, "i6_rescore_max_MB" -> 1.403, "asym_i6verify_i4draft_GB_per_tok" -> 13.943, "asym_speedup_vs_base" -> 2.155, "asym_tok_s_at_273GBs" -> 19.58}
```
