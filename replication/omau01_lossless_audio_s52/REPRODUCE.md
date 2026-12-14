# Reproduce omau01_lossless_audio_s52 (DISC-20261213-019)

1. Compile witness: `~/omega-mv/seed/out/omc < src/omsci_omau01_lossless_audio_s52.om > /tmp/omau01_lossless_audio_s52.a64`
2. Run witness & capsule verifier: `~/.local/bin/omega-inspector verify-capsule paper/omau01_lossless_audio_s52.omp`
3. Check Lean 4.36.0 proof: `timeout --kill-after=10s 120s lean -DwarningAsError=true proofs/Omau01LosslessAudioS52Law.lean`
4. Render LaTeX & check layout: `discovery-fulfill --check-layout /tmp/01-omau01_lossless_audio_s52.tex`
