# Reproduce arithmetic_doctrine_v1_3_m0 (DISC-20261213-011)

1. Compile witness: `~/omega-mv/seed/out/omc < src/omsci_arithmetic_doctrine_v1_3_m0.om > /tmp/arithmetic_doctrine_v1_3_m0.a64`
2. Run witness & capsule verifier: `~/.local/bin/omega-inspector verify-capsule paper/arithmetic_doctrine_v1_3_m0.omp`
3. Check Lean 4.36.0 proof: `timeout --kill-after=10s 120s lean -DwarningAsError=true proofs/ArithmeticDoctrineV13M0Law.lean`
4. Render LaTeX & check layout: `discovery-fulfill --check-layout /tmp/01-arithmetic_doctrine_v1_3_m0.tex`
