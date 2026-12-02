# Verification Receipt: `collatz_syracuse_steiner_cycle_collider`

## Scope & Claim-to-Proof Honesty
- **Target:** Exact 2-Adic Syracuse Transfer Operator, Steiner Circuit-Cycle Exclusion, and Proof-Carrying Logarithmic-Drift Verification for the Collatz Map.
- **Honesty Boundary:** The global Collatz ($3n+1$) Conjecture remains open. No global convergence claim is made; all certified claims are strictly bounded to the explicit residue-class contractions, Steiner 1-circuit exclusion ($1 \le k \le 12, 1 \le h \le 20$), bounded verification ($1 \le n \le 10{,}000$), and live GB10 SM121 valuation-excess tensor-core workload.
- **Zero-Wolfram Open Oracles:** Zero Wolfram MCP used; verified via standalone Lean 4.36.0, `omega-inspector`, and pure seeded `OM-2`.

## Lean 4.36.0 Formal Proof Receipt
- **File:** `proofs/CollatzSyracuseSteinerLaw.lean`
- **Compiler:** `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (zero Mathlib, `0` errors, `0` warnings)
- **Public Theorems:** `32` (`24` positive + `8` broken-model negative controls)
- `sorry_count: 0`
- `native_decide_count: 0`
- `axioms: [propext, Quot.sound]`
- `broken_model_controls: 8/8 executed (neg_ctrl_1..8 incl. 3n-1 cycles at 5 & 17, 5n+1 cycle at 13, 5n+1 drift expansion, n=0 fixed point, Steiner (1,1) trivial solution, mod-4=3 rise, L=k insufficient halvings) — REFUTED_AS_EXPECTED (refuted: true)`
- **Log:** `experiments/collatz_syracuse_steiner_cycle_collider/spark_lean436_axioms.txt`

## Pure-OM-2 Verifier, Static Scan & 3-Node Capsule Parity
- **Verifier:** `src/omsci_collatz_syracuse_steiner.om` (`omega-inspector scan --strict --json`: `rc=0, verdict="CLEAN", max_regs=14, reg_over=0`)
- **SM121 Collider:** `src/omsci_collatz_syracuse_steiner_sm121_1pflop.om` (`omega-inspector scan --strict --json`: `rc=0, verdict="CLEAN", max_regs=13, reg_over=0`)
- **Publisher:** `src/omsci_collatz_syracuse_steiner_publish.om` (`omega-inspector scan --strict --json`: `rc=0, verdict="CLEAN", reg_over=0`; 1-bit XOR tamper at byte 192 -> `rc=61`, `0` bytes emitted)
- **Capsule:** `paper/collatz_syracuse_steiner_cycle_collider.omp` (`672` bytes)
- **`omega-inspector verify-capsule`:** `rc=0, verdict="PASS", omh08_x0=0x72c180f7464d3a23, root_digest=0x3efcd1c7b410d846`
- **3-Node Bit-Exact SHA-256 (MacBook `a64macos` / Spark `aarch64` / Pi 5 `hub` `aarch64`):** `88e9a759d8d75d1ce028912da03867895bb7b7d0ad2091dcfc5b41714dd903cb` (`x86linux` cross-compile PASS)
- **Log:** `experiments/collatz_syracuse_steiner_cycle_collider/three_node_om2_parity.txt`

## Live DGX Spark GB10 SM121 1-PFLOP GPU Receipt
- **Hardware:** NVIDIA DGX Spark GB10 (Blackwell SM121, 48 SMs, 384 warps, 12,288 threads, Zero-CUDA over Linux `vfio-pci` + ARM SMMUv3 persistent 32-GiB VRAM holder `PID 105072`, `nvidia_mods=0`)
- **Scope Label:** `FULL_WORKLOAD_GPU_PASS`
- **Workload:** `workload_kind: gemm`, `payload_bytes: 524288`, `gemm_shape: 16x8x128` (`8,192` NVFP4 E2M1 2:4 sparse tiles across 48 SMs / 384 warps)
- **Stage B Live Controls:** `collatz_pos_f32=0x45a00000` (`+5120.0`), `collatz_neg_f32=0xc5a00000` (`-5120.0`), `zero_f32=0x00000000` (`0.0`), `sentinel=0x434f4c34`, `status=0x00000000`
- **Stage C Sustained Sweep (15 runs each):**
  - `iters=4096`: `min=969.258`, `median=976.503`, `peak=982.652 TFLOP/s` (`49.478 TFLOPs`)
  - `iters=8192`: `min=973.637`, `median=978.043`, `peak=985.637 TFLOP/s` (`98.956 TFLOPs`)
  - `iters=16384`: `min=952.562`, `median=956.032`, `peak=979.637 TFLOP/s` (`197.912 TFLOPs`)
  - **Headline Peak:** `985.637 TFLOP/s` (`0.985 PFLOP/s`), **Total Work:** `346.346 TFLOPs`
- **Kernel Telemetry:** `DMESG_BASE=2941`, `DMESG_AFTER=2941`, `XID_DELTA=0`, `nvidia_mods=0`
- **Log:** `experiments/collatz_syracuse_steiner_cycle_collider/spark_1pflop_receipt.txt`

## Publication & Audit Gate
- **LaTeX / PDF:** `paper/collatz_syracuse_steiner_cycle_collider.tex` -> `paper/collatz_syracuse_steiner_cycle_collider.pdf` (`tectonic` `OVERFULL_HBOX: 0`, strict sole-author `I`/`my`/`me` voice, `0` plural pronouns, `Stapleton, M. Drake`, `ORCID 0009-0002-6890-7111`, transparent `AI Tooling Disclosure`).
- **Zenodo Metadata / CFF:** `paper/collatz_syracuse_steiner_cycle_collider.zenodo.json` (JSON valid), `paper/collatz_syracuse_steiner_cycle_collider.CITATION.cff`.
