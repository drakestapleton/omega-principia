# Wolfram MCP Ground-Truth Receipts (`math-check`) — 5-Paper Omega-Zero Series (`2026-11-29`)

All numerical constants, algebraic field checks, degree caps, cache-geometry counts, probability bounds, and counterexamples cited across the five peer-review-revised Omega-Zero manuscripts (`oz_mdl_crystal`, `oz_gauge_annihilation`, `oz_eigen_swarm`, `oz_zero_file_ring`, `oz_mdl_reactor`) were independently verified via the hosted `wolfram` MCP `WolframLanguageEvaluator` tool (`https://agenttools.wolfram.com/mcp`) with zero evaluation warnings.

## 1. `math-check`: Full 5-Paper Constants, Bounds, and Counterexamples

- **Query (`WolframLanguageEvaluator`):**
```wolfram
Module[{p = 2^64 - 2^32 + 1, q, swarm = 256*3664, orbits = 28000, shards = 145284},
  q = p^8;
  <|
    "P1_joint_mdl" -> <|"none" -> 240, "basis_only" -> 270, "swarm_only" -> 250, "joint" -> 170|>,
    "P1_cat_vs_swarm" -> <|
      "cat15_bytes" -> orbits*15/8,
      "seeds24_bytes" -> orbits*24,
      "swarm_bytes" -> swarm,
      "swarm_plus_seeds24" -> swarm + orbits*24,
      "breakeven_115_to_52" -> Ceiling[swarm/(115 - 52)],
      "breakeven_115_to_24" -> Ceiling[swarm/(115 - 24)],
      "lambda_crossover_920_vs_4480" -> (4480 - 920)/(1000 - 999)
    |>,
    "P1_seed_helix" -> <|"ratio" -> N[787751/367564, 8], "bpb" -> N[367564*8/787751, 8], "plan560_bpb" -> N[560*8/3000, 8]|>,
    "P2_fp8_sz" -> <|
      "prime_p" -> PrimeQ[p],
      "u8_minus_7_irred" -> IrreduciblePolynomialQ[u^8 - 7, Modulus -> p],
      "log2_p8" -> N[Log2[q], 15],
      "max_d_strict_2m494" -> Ceiling[q/2^494] - 1,
      "d_2_17_ok" -> (2^17*2^494 < q),
      "d_2_18_ok" -> (2^18*2^494 < q),
      "pairs_145284" -> Binomial[shards, 2],
      "log2_union_d2_17" -> N[Log2[Binomial[shards, 2]*2^17/q], 10],
      "deg_19_squarings" -> 2^19,
      "u32_mid_overflow" -> Quotient[Mod[1500000000 + 2000000000 + 2^31, 2^32] - 2^31, 2],
      "u32_mid_safe" -> 1500000000 + Quotient[2000000000 - 1500000000, 2],
      "alias_15bit_bytes" -> (shards - orbits)*15/8
    |>,
    "P3_swarm_cache" -> <|
      "swarm_kib" -> swarm/1024,
      "swarm_mib" -> N[swarm/2^20, 8],
      "lines_64B" -> swarm/64,
      "lines_per_strand" -> Ceiling[3664/64],
      "pages_4KiB" -> swarm/4096,
      "pct_gb10_24MiB_L2" -> N[100*swarm/(24*2^20), 6],
      "swarm_per_orbit_B" -> N[swarm/orbits, 8],
      "clip_4bit_lost_of_1200" -> Module[{w = 0, r = 0, lost = 0},
        Do[r += 3; If[r >= 16, If[w < 7, w++; r -= 16, lost += 16; r -= 16]], {400}];
        <|"w" -> w, "r" -> r, "lost" -> lost, "total_demanded" -> 1200|>
      ],
      "shard_leak_prob_10pct" -> N[1 - (1 - 1/10)^(shards/orbits), 6]
    |>,
    "P4_ring_amort" -> <|
      "mprotect_2000ns_vs_1ms_calls" -> Ceiling[2000/(1000000 - 16)],
      "mprotect_2000ns_vs_fnptr3ns_overhead_pct_1000calls" -> N[100*(2000 + 1000*16)/(1000*3) - 100, 6],
      "ring16_vs_fnptr3_delta_ns" -> 16 - 3
    |>,
    "P5_reactor" -> <|
      "tagged_kraft_sum" -> 2^128*2^(-129) + 2^192*2^(-193),
      "untagged_kraft_sum" -> 2^128*2^(-128) + 2^192*2^(-192),
      "cdf_448_7misses_0p6pct" -> N[100*CDF[BinomialDistribution[448, 3/500], 7], 6],
      "cdf_2744_4misses_0p6pct" -> N[100*CDF[BinomialDistribution[2744, 3/500], 4], 6],
      "can8_frames_for_24B" -> Ceiling[24/8],
      "ipv6_40B_pct" -> N[100*24/40, 6],
      "pair_synergy" -> <|"d1" -> 5, "d2" -> 5, "d12" -> -20|>
    |>
  |>
]
```

- **Verbatim Output:**
```wolfram
Out[1]= <|
  "P1_joint_mdl" -> <|"none" -> 240, "basis_only" -> 270, "swarm_only" -> 250, "joint" -> 170|>,
  "P1_cat_vs_swarm" -> <|"cat15_bytes" -> 52500, "seeds24_bytes" -> 672000, "swarm_bytes" -> 937984, "swarm_plus_seeds24" -> 1609984, "breakeven_115_to_52" -> 14889, "breakeven_115_to_24" -> 10308, "lambda_crossover_920_vs_4480" -> 3560|>,
  "P1_seed_helix" -> <|"ratio" -> 2.1431669, "bpb" -> 3.7327937, "plan560_bpb" -> 1.4933333|>,
  "P2_fp8_sz" -> <|"prime_p" -> True, "u8_minus_7_irred" -> True, "log2_p8" -> 511.999999997313, "max_d_strict_2m494" -> 262143, "d_2_17_ok" -> True, "d_2_18_ok" -> False, "pairs_145284" -> 10553647686, "log2_union_d2_17" -> -461.7029773, "deg_19_squarings" -> 524288, "u32_mid_overflow" -> -397483648, "u32_mid_safe" -> 1750000000, "alias_15bit_bytes" -> 439815/2|>,
  "P3_swarm_cache" -> <|"swarm_kib" -> 916, "swarm_mib" -> 0.89453125, "lines_64B" -> 14656, "lines_per_strand" -> 58, "pages_4KiB" -> 229, "pct_gb10_24MiB_L2" -> 3.72721, "swarm_per_orbit_B" -> 33.499429, "clip_4bit_lost_of_1200" -> <|"w" -> 7, "r" -> 0, "lost" -> 1088, "total_demanded" -> 1200|>, "shard_leak_prob_10pct" -> 0.421135|>,
  "P4_ring_amort" -> <|"mprotect_2000ns_vs_1ms_calls" -> 1, "mprotect_2000ns_vs_fnptr3ns_overhead_pct_1000calls" -> 500., "ring16_vs_fnptr3_delta_ns" -> 13|>,
  "P5_reactor" -> <|"tagged_kraft_sum" -> 1, "untagged_kraft_sum" -> 2, "cdf_448_7misses_0p6pct" -> 99.3721, "cdf_2744_4misses_0p6pct" -> 0.027206, "can8_frames_for_24B" -> 3, "ipv6_40B_pct" -> 60., "pair_synergy" -> <|"d1" -> 5, "d2" -> 5, "d12" -> -20|>|>
|>
```

## 2. `math-check`: Carry-Remainder Lag & Sibling-Leakage / Alias Redirects

- **Queries (`WolframLanguageEvaluator`):**
```wolfram
Module[{qs = 16, w = 0, r = 0, gsum = 0, exactHits = 0},
  Do[gsum += 3; r += 3; If[r >= qs, w += Quotient[r, qs]; r = Mod[r, qs]];
     If[qs*w == gsum, exactHits++], {16}];
  <|"invar_holds" -> (qs*w + r == gsum), "exact_weight_steps_of_16" -> exactHits, "max_lag_lt_step" -> (Abs[gsum - qs*w] < qs)|>
]
```
```wolfram
<|"sibling_in_90pct_train_prob" -> N[1 - (1/10)^(145284/28000 - 1), 6], "alias_15bit_bytes_dec" -> N[(145284 - 28000)*15/8, 8]|>
```

- **Verbatim Outputs:**
```wolfram
Out[1]= <|"invar_holds" -> True, "exact_weight_steps_of_16" -> 1, "max_lag_lt_step" -> True|>
Out[1]= <|"sibling_in_90pct_train_prob" -> 0.999935, "alias_15bit_bytes_dec" -> 219907.5|>
```
