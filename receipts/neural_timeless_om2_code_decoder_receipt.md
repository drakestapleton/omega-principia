# Receipt: Paper #80 — `neural_timeless_om2_code_decoder`

- **Paper ID:** `paper80_neural_timeless_om2_code_decoder`
- **Title:** Prefix-Masked Causal Impossibility & Bidirectional Compiler-Gradient Timeless Relaxation (BCG-TR) for OM-2 Code Generation: Real omc Pass Rates & Lean 4 Proofs
- **Lean 4 Proof:** `proofs/NeuralTimelessDecoderLaw.lean` (`24/24` theorems, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Quot.sound]`, `broken_model_controls: 6`, `negative_controls: 6` `neg_ctrl_*` refuted)
- **Pure-`OM-2` & `omega-inspector` (Zero Wolfram — Open Oracles Only):**
  - `src/omsci_neural_timeless_decoder.om`: `omega-inspector scan --strict --json` -> `rc=0, CLEAN, max_regs=11, reg_over=0`
  - `src/omsci_neural_timeless_decoder_20core.om`: `omega-inspector scan --strict --json` -> `rc=0, CLEAN, max_regs=11, reg_over=0`
  - `src/omsci_neural_timeless_decoder_publish.om`: `omega-inspector scan --strict --json` -> `rc=0, CLEAN, max_regs=11, reg_over=0`, tamper `rc=61`
  - `omega-inspector verify-capsule --json paper/neural_timeless_om2_code_decoder.omp` -> `rc=0, verdict=PASS, omh08_x0=0x5d69b966af2832c8, root_digest=0x0895443a339b54d2`
- **3-Node Bit-Exact `.omp` Parity (`paper/neural_timeless_om2_code_decoder.omp`, `672 B`, FD 3 output):**
  - MacBook (`Darwin/arm64`): `ab6dfe7c60c2ef78bf166d2fb95acdebfb529d7cbcfa89fa3e0f39044740d4ed`
  - DGX Spark (`Linux/aarch64`): `ab6dfe7c60c2ef78bf166d2fb95acdebfb529d7cbcfa89fa3e0f39044740d4ed`
  - Raspberry Pi 5 `hub` (`Linux/aarch64`): `ab6dfe7c60c2ef78bf166d2fb95acdebfb529d7cbcfa89fa3e0f39044740d4ed`
- **Empirical Receipts (CPU-Only, Zero GPU Claims):**
  - `receipts/neural_timeless_real_omc_eval.txt`: `384` materialized `.om` programs (`128x3`), real `omc` + `omega-inspector --strict`: BCG-TR `128/128` (`100.00%`) vs prefix-masked causal `10/128` (`7.81%`) vs unconstrained causal `2/128` (`1.56%`).
  - `receipts/neural_timeless_decoder_20core.txt`: `65,536/65,536` (`100.00%`) on 20-core Grace ARMv9 (`420 ms`, `0` causal wins, `0` Lyapunov regressions).
- **Typesetting & Voice:** `tectonic` `OVERFULL_HBOX: 0`, strict sole-author `I`/`my`/`me` (`0` plural pronouns).
