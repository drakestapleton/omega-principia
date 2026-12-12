# Omega Coder role edits, replication receipt

Recorded 12 December 2026 by OpenAI Codex for M. Drake Stapleton. Internal replication from C5 step 1825 on the Spark AArch64 CPU. The primary comparison used a single greedy completion per instruction and declaration, with no examples at inference. The grader ran after generation. No promotion.

## Neural replay

All ten model files matched their original hashes. Nine of nine patch files were independently rederived byte for byte and inverted to their exact parents. An inverse on the wrong model failed with exit 65 and emitted no model. The controller selected B2 for rejection at 9/12 with 2/4 controls and held B3 at candidate status at 11/12 with 4/4 controls. Practice traces, diagnostic contrasts, all six probe logs and binary traces matched. One low-priority probe run timed out. The complete probe replay from the unpacked release passed.

Across 21 CPU runs all 504 new answers matched the archived bytes. All 504 verdicts agreed outside the three clock fields. Regrading the archived programs using archived metrics reproduced the full 504 verdicts. These are repeated tasks and arms, not 504 distinct requests. All three overlap screens reproduced. The follow-up invalid draw failed validation again and its correction reproduced the amended tasks.

| Arm | Compiled of 48 | Strict of 48 | Strict after 14 text exclusions |
|---|---:|---:|---:|
| C5 | 16 | 16 | 2/34 |
| B3 | 48 | 32 | 19/34 |
| C | 16 | 16 | 2/34 |
| D | 48 | 32 | 19/34 |
| E | 16 | 16 | 2/34 |

B3 gained 17 mutations and lost one control. The filtered set omits that loss. On 24 follow-up requests B4 scored 12 versus 7 for B3. It missed every index XOR request and lost one element case. The release includes this rejected edit and its matched control.

From a new extraction, SHA-256 verified all 37 chunks, 1,182 study files and the original checkpoint. The compiler reproduced itself and all binaries. Repacking C5, restoring B3, replaying the in-place addition demo and regrading 504 answers succeeded. The longer checks above used the corresponding release tree with separate output directories.

## Collider and proof verification

Both native units compiled with the pinned seed and the Omega MCP. The compiler SHA-256 is 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3. The Principia compiler used for the independent build is 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173. The Apple Silicon compiler is 31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72.

Spark and Raspberry Pi AArch64 Linux, signed a64macos and QEMU x86linux reproduced capsule SHA-256 c8f7279df7e5f5392a6ace7fc4bc308fd09d2d2421c503e831f083f49bb81e01. Each rejected 5376/5376 single-bit mutants. The publication program emitted TeX, metadata and CFF only after checking the capsule. Corrupt, truncated and extended records failed with exit 61. The neural replay is qualified on Spark alone.

Lean 4.36.0 checked 18 declarations. The exact per-declaration lists are in axioms.txt.

```text
sorry_count = 0
native_decide_count = 0
axioms = [propext, Classical.choice, Quot.sound]
negative_controls = 6
```

Negative controls refuted the wrong loop visit, packed stride, inverse, prefix boundary, value source and XOR generalization.

## Omega Inspector

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":31,"edges":46,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":31,"edges":40,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xc465e9855f04c561","root_digest":"0x13a828f89fbba952"}
```
