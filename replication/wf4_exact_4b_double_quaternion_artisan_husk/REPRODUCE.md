# Reproduce wf4_exact_4b_double_quaternion_artisan_husk (DISC-20261214-001)

1. Compile witness: `~/omega-mv/seed/out/omc < src/omsci_wf4_exact_4b_double_quaternion_artisan_husk.om > /tmp/wf4_exact_4b_double_quaternion_artisan_husk.a64`
2. Run witness & capsule verifier: `~/.local/bin/omega-inspector verify-capsule paper/wf4_exact_4b_double_quaternion_artisan_husk.omp`
3. Check Lean 4.36.0 proof: `timeout --kill-after=10s 120s lean -DwarningAsError=true proofs/Wf4Exact4bDoubleQuaternionArtisanHuskLaw.lean`
4. Render LaTeX & check layout: `discovery-fulfill --check-layout /tmp/01-wf4_exact_4b_double_quaternion_artisan_husk.tex`
