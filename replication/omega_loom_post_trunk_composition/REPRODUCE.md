# Reproduce omega_loom_post_trunk_composition (DISC-20261213-009)

1. Compile witness: `~/omega-mv/seed/out/omc < src/omsci_omega_loom_post_trunk_composition.om > /tmp/omega_loom_post_trunk_composition.a64`
2. Run witness & capsule verifier: `~/.local/bin/omega-inspector verify-capsule paper/omega_loom_post_trunk_composition.omp`
3. Check Lean 4.36.0 proof: `timeout --kill-after=10s 120s lean -DwarningAsError=true proofs/OmegaLoomPostTrunkCompositionLaw.lean`
4. Render LaTeX & check layout: `discovery-fulfill --check-layout /tmp/01-omega_loom_post_trunk_composition.tex`
