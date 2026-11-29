# Layer 5 Blind Specification — Bounded Clock-Offset & Delay-Asymmetry Intervals

## Exchange Semantics

Each row in `exchanges_l05.tsv` (`session_id\tregime\texch_id\ta1\tb2\tb3\ta4`) records one 4-timestamp round-trip message exchange between Node A and Node B:
- `a1`: Node A send timestamp (Node A clock)
- `b2`: Node B receive timestamp (Node B clock)
- `b3`: Node B reply send timestamp (Node B clock, `b3 >= b2`)
- `a4`: Node A reply receive timestamp (Node A clock, `a4 >= a1`)

True clock offset is defined as `theta = B - A` (so a physical instant occurring at `t_A` on A's clock occurs at `t_B = t_A + theta` on B's clock under equal tick rates). Outbound delay `d_out >= 0` and return delay `d_ret >= 0` are strongly asymmetric (`d_out != d_ret`) and hidden.

## Regimes (`8` Sessions × `20` Exchanges = `160` Rows)

1. **`exact_int` (`s5a_0..s5a_3`, 4 sessions)**:
   - Exact integer ticks, equal tick rates (`rate_B = rate_A`), stable offset `theta`, nonnegative asymmetric delays.
   - Exact feasible interval: `theta ∈ [max_i (b3_i - a4_i), min_i (b2_i - a1_i)]`.
2. **`quant_rate` (`s5b_0..s5b_1`, 2 sessions)**:
   - Clock quantization `dq = 4` ticks (`floor(t / 4) * 4` on both clocks) PLUS small unknown linear rate drift `|dr| <= eps_r = 0.01` over the session span (`B_true(t_A) = theta0 + t_A + dr * (t_A - t_A0)`).
   - Valid interval bounds must account for `dq = 4` quantization error and `eps_r = 0.01` rate-drift uncertainty across the session span!
3. **`blind_integrity` (`s5c_0..s5c_1`, 2 blinded sessions)**:
   - Exact integer ticks (`dq = 1`, `dr = 0`), shuffled order: one session is valid (stable offset) and one session suffers a mid-session offset jump violating the stable-offset assumption (detectable via empty feasible intersection!).

*Private truth (`true_theta0`, `dr_ppm`, and which 5C session is corrupted) is sealed in `scorer_private/layer_05/truth_l05.tsv`.*
