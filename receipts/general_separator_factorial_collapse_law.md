# Receipt — General $j!$-Fold Separator State-Space Collapse Law & Exact $(j-1)$-Bit Chain-Order Gate Bijections

- **Paper slug:** `general_separator_factorial_collapse_law`
- **Live Zenodo DOI:** `10.5281/zenodo.24852437` (Concept DOI `10.5281/zenodo.24852436`, URL: https://zenodo.org/records/24852437)
- **Date:** 2026-12-04
- **Author:** M. Drake Stapleton (solo human author; AI tooling disclosed transparently in manuscript)
- **License:** Apache-2.0 WITH LLVM-exception (code/proofs), CC-BY-4.0 (manuscript)

## Verified Claims & Exact Numbers
1. **General $j!$-Fold Separator State-Space Collapse ($w=1..10$):**
   - Naive ordered-bridge state count $B(w) = \sum_{j=0}^{\lfloor(w-1)/2\rfloor} \frac{w!}{(w-2j-1)!} 2^{w-2j-1}$.
   - Canonical forgetting state count $F(w) = \sum_{j=0}^{\lfloor(w-1)/2\rfloor} \frac{w!}{(w-2j-1)!\,j!} 2^{w-2j-1}$.
   - $w=1..4$: $F(w) = B(w) = [1, 4, 18, 80]$ ($0.00\%$ collapse).
   - $w=5$ (phase threshold): $F(5)=380 < B(5)=440$ ($-60$, $13.64\%$).
   - $w=6$: $F(6)=1{,}872 < B(6)=2{,}592$ ($-720$, $27.78\%$).
   - $w=7$: $F(7)=9{,}688 < B(7)=18{,}928$ ($-9{,}240$, $48.82\%$).
   - $w=8$: $F(8)=52{,}096 < B(8)=146{,}176$ ($-94{,}080$, $64.36\%$).
   - $w=9$: $F(9)=291{,}600 < B(9)=1{,}365{,}120$ ($-1{,}073{,}520$, $78.64\%$).
   - $w=10$: $F(10)=1{,}689{,}920 < B(10)=13{,}160{,}960$ ($-11{,}471{,}040$, $87.16\%$, $>7.78\times$ fewer states).
2. **Minimal $(j-1)$-Bit Chain-Order Gate & Right-Side Gluing Bijection:**
   - $S_2$ ($1$-bit gate): accepts $1/2$ permutations.
   - $S_3$ ($2$-bit gate): accepts $1/6$ permutations; dropping either bit admits $3$ orders; all $6$ right-side bridge traversals glue into pairwise-distinct single-component Hamiltonian tours.
   - $S_4$ ($3$-bit gate): accepts $1/24$ permutations; dropping bit $0,1,2$ admits $4,6,4$ orders; ungated admits $23$ false twist orders; all $24$ right-side bridge traversals glue into pairwise-distinct single-component Hamiltonian tours.
   - Truncating to $k \le 2$ ($j \le 1$) omits $5{,}880$ valid $j=3$ states at $w=7$.

## Formal Lean 4 Verification (DGX Spark Lean 4.36.0)
- **File:** `proofs/GeneralSeparatorFactorialCollapseLaw.lean`
- **Status:** `LEAN_GEN_COLLAPSE_PASS_ZERO_WARNINGS` (`0 sorry`, `0 native_decide`, `0` warnings, `#print axioms: [propext]`).
- **Theorems (`18` total: `12` positive + `6` `broken_model_controls` refuted):**
  - Positive: `b_dim_exact_1_to_5`, `b_dim_exact_6_to_10`, `f_dim_exact_1_to_5`, `f_dim_exact_6_to_10`, `collapse_threshold_at_w5`, `collapse_savings_monotone_w5_to_w10`, `perms_cards_factorial`, `gate_s2_exact_unique`, `gate_s3_exact_unique`, `gate_s4_exact_unique`, `right_gluing_s3_all_6_hamiltonian_and_distinct`, `right_gluing_s4_all_24_hamiltonian_and_distinct`.
  - `broken_model_controls` (`6/6` refuted): `neg_ctrl_s3_drop_bit0_admits_twists`, `neg_ctrl_s3_drop_bit1_admits_twists`, `neg_ctrl_s4_drop_any_bit_admits_twists`, `neg_ctrl_ungated_s4_admits_23_twists`, `neg_ctrl_w7_k2_cap_omits_5880_states`, `neg_ctrl_b10_wastes_11471040_states`.

## Pure Seeded `OM-2` & 3-Node `OMSC01` Capsule Parity
- `omega-inspector scan --strict --json src/omsci_general_separator_factorial_collapse_law.om` -> `rc=0 CLEAN`
- `omega-inspector scan --strict --json src/omsci_general_separator_factorial_collapse_law_publish.om` -> `rc=0 CLEAN`
- **672-byte capsule:** `paper/general_separator_factorial_collapse_law.omp`
  - **MacBook SHA-256:** `f6076406a3bdeff436cce6afb098c5da95e96d8afb52c54d458942e94bd17046`
  - **DGX Spark SHA-256:** `f6076406a3bdeff436cce6afb098c5da95e96d8afb52c54d458942e94bd17046`
  - **Raspberry Pi 5 (`hub`) SHA-256:** `f6076406a3bdeff436cce6afb098c5da95e96d8afb52c54d458942e94bd17046`
  - `omh08_x0`: `0xf2b82888a73e63cd`
  - `root_digest`: `0xbb1e4a63ebc2c169`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; 1-bit byte-100 tamper: `rc=62 FAIL` (both `omega-inspector` and publisher).
- **Manuscript hygiene:** `PLURAL_HITS=0`, `OVERFULL_HBOX=0`, Zenodo JSON valid, live URL HTTP `200 OK`.

## Honest Scope Boundary
- This paper proves the general combinatorial $j!$-fold state-space collapse law ($w=1..10$) and exact $(j-1)$-bit chain-order gate bijections ($S_2, S_3, S_4$) formally in Lean 4 and pure `OM-2`. Empirical full-graph width-5 transfer-matrix parity against Held-Karp (`0/40` mismatches, `n<=60`) is verified separately in companion Paper #344 (`10.5281/zenodo.24851578`).
