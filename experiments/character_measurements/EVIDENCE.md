# Evidence for the measurement experiments

14 December 2026. This is a reproducible experiment. The calculations, mathematical proofs and hardware runs have different scopes.

## What ran

The active workflow uses Omega for calculations and for proof checking. See [the native build](om34/README.md#replay) for the one-command replay.

The [seven-square comparison](plaquettes/EVIDENCE.md) separates 14 new arithmetic and sign theorems from 48 constructed transitions. The hosts checked the entire transfer matrices and recovered all 24 labeled graphs from the single and pair observations. A swap preserved every power sum while changing two labeled triples. The example has a finite state space and supplies no continuum conclusion.

The [two-band record](resolution/steps/bands/EVIDENCE.md) separates predictions at familiar positions from a test on new integers and a later study of endpoint effects. It includes two native Evidentia objects with 44 locally added theorems, six OM-4 capsules, the failed original endpoint and every scored estimate. [Compare the complete results](resolution/steps/bands/README.md).

| Check | Files | Observed result |
| --- | --- | --- |
| Seeded Omega on Apple Silicon | [Build, checks and certificate](evidence/MacRun.txt) | Both units built for a64macos. Both signed binaries passed replay. |
| Seeded Omega on Linux ARM64 | [Build, checks and certificate](evidence/LinuxRun.txt) | The compiler matched the harness pin. Both binaries passed replay. |
| Byte identity | [Replay digests](evidence/replay.sha256) | All 53 generated output files from the Linux run matched the Mac outputs. These character and observation paths are populated by `make check`. |
| Static inspection | [Three reports](evidence/Inspector.txt) | All three verdicts CLEAN. Heuristic counters remain visible. |
| Zeta search and reconstruction | [Mac](evidence/MacWaves.txt) and [Linux](evidence/LinuxWaves.txt) | The third program reproduced the search, finite reconstruction and controls on each target. |
| Longer search and neighbor correction | [Protocols, logs and proof terms](resolution/REPLAY.md) | The first 32,768 heights agree with Platt at nine places. On 5,120 new integers the corrected method retained all 546 positives with 411 false alarms. |
| External heights | [Mac](evidence/MacExternal.txt) and [Linux](evidence/LinuxExternal.txt) | All first 16,384 selected heights agree with the LMFDB data rounded to nine decimal places. [Data provenance and differences](WAVES.md#finding-heights-offline). |
| Thermal sweep | [Search and controls](sm121/thermal/README.md) | Both platforms reproduced the 288 readings, 12 choices and late comparison. |
| OM-3 and OM-4 | [Apple](om34/evidence/Apple.txt) and [Linux](om34/evidence/Linux.txt) | Native proof, signed channels, all 42 public packets, two evidence tiers and their negative controls. The Linux log includes the original profile programs. |
| Native cutoff check | [Certificate](proofs/Cut.omev2), [Mac](evidence/MacCut.txt) and [Linux](evidence/LinuxCut.txt) | Monotone decision rule, 23 declarations, zero axioms. A reversed decision was rejected. |
| SM121 arithmetic | [Code, test data, offline and proof logs](sm121/README.md) | Both platforms agreed on 29 batches of sign changes and a separate basis test. The recombined estimates kept every decision. The SM121 hardware status is `verdict=NOT_RUN` in this replay. |
| Native Evidentia | [Certificate](proofs/Butterfly.omev2), [success](evidence/MacNative.txt), [rejection](evidence/MacNegative.txt), [Linux build and replay](evidence/LinuxNative.txt) | 45 declarations including dependencies, zero declared axioms. The deliberately wrong extension was rejected with exit 76. |

The two compiler identities are separate. The unmodified Linux seed is from `omega-mv` commit `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8`, SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. The Mac compiler SHA-256 is `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`. The three input units are identical across machines except for the Mac target line that the build prepends. The Omega compiler connection returned a closed transport. The runs here invoked the actual compilers and checkers directly.

The inspector was run in strict mode, SHA-256 `a2bc244449fd22d66e9d87d41766e32a3c5f154a2ae1143ecd14350b12c9b53d`. Its register estimates include two warnings in observations and five in waves. Both compilers accepted the units. The XOR tests form mask parity or inspect selected bits. The bounded reads and writes have been checked separately. The `stress` fixture reaches nine axes, the two signed input limits and a large sum of squares. The all-positive fixture exercises the maximum third moment. These are finite checks of the programs.

## Earlier evidence

These files record the independent checks at revision `144a78ff`. They are preserved with the original reports. The active Omega targets do not invoke them, import their terms or rely on their verdicts. Earlier results about the full real integral, analytic estimates and arbitrary dimensions have wider scope than the new native certificates.

| Earlier check | Files | Scope |
| --- | --- | --- |
| Wave calculations | [Identities](proofs/Waves.lean), [axioms](evidence/Waves.txt), [audit](proofs/WaveAudit.lean) and [output](evidence/WaveAudit.txt) | 13 theorems. All 52,206 decisions agreed in an independent polar evaluation. |
| Character mathematics | [Source](proofs/Characters.lean) and [axioms](evidence/Lean.txt) | Orthogonality, inversion, energy, complement ambiguity, error, conditional recovery and lower bound on binary probes. |
| Radiation | [Source](proofs/Planck.lean) and [axioms](evidence/Planck.txt) | Division test, low-frequency bound, classical cutoff, expansion, integral and value at 4, ratio at 2 and 4, tail estimates. |
| Concentration | [Source](proofs/Participation.lean) and [axioms](evidence/Participation.txt) | Positive denominators, collision identity, bounds, scaling, transfer ratio, two-token threshold and lost direction. |
| Independent data audit | [Source](proofs/Audit.lean) and [output](evidence/Audit.txt) | Prime-power labels and enclosures, seven filters, heat tables, dense trace products, counts and thresholds. |
| Broken identity | [Source](proofs/Broken.lean) and [diagnostic](evidence/LeanNegative.txt) | A character and its complement were falsely equated at one odd point. The kernel rejected the proof. |
| Tensor model | [Source](sm121/proofs/TensorCheck.lean), [report](sm121/evidence/TensorCheck.txt), [replay](sm121/evidence/ProofReplay.txt), [broken model](sm121/proofs/BrokenTensor.lean) and [rejections](sm121/evidence/BrokenTensor.txt) | Nine checks of index, radix, bound and threshold statements. |

Mathlib gives division a total definition at zero. That convention does not make multiplication by zero invertible. The two elementary statements at the start of Planck.lean ask directly about the solutions of $0q=1$ and $0q=0$. The radiation proof uses strictly positive frequencies and indices starting at one. Its shift from Mathlib’s all-natural series discards an index-zero term defined there as zero. Every operational denominator in `count` is checked using positive input mass.

The [replay log](evidence/LeanReplay.txt) covers the executable audit, successful comparison of the three axiom reports and the broken case. The proofs use mathematical integers, finite sets, real or complex numbers as appropriate. The signed machine arrays map to functions on subsets in increasing bit-mask order. The audit is an executable reference using arbitrary-size integers. It cannot establish correctness for arbitrary machine inputs.

```text
sorry_count=0
native_decide_count=0
axioms=[propext, Classical.choice, Quot.sound]
negative control rejected (Broken.lean, exit 1)
```

## Native certificate replay

Use an `omega-evidentia` checkout at `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. Set `EV` to that directory and `EV_BIN` to the directory containing its native store and version-2 kernel. Use the repository’s matching native build for that tool. The Linux build used its own compiler with digest in [the build log](evidence/LinuxNative.txt).

```sh
make certify EV="$EV" EV_BIN="$EV_BIN"
make cut-certificate EV="$EV" EV_BIN="$EV_BIN"
```

The recipe appends the [sign and pair-addition declarations](proofs/Butterfly.evp) to the pinned induction and arithmetic specifications. It regenerates the certificate, compares bytes, requires root `8497412dbc4f42c11d9c4f7471221a625e0c9d3be6e8b34f6941d028f69cdf21` with no axioms, and runs the [wrong equation](proofs/Wrong.evp). The Mac kernel reports its self-hash as unavailable. The independently measured SHA-256 values on Mac are `7116637600b01018aa408f8173043f7c81c4499fddca6e3a5ede07f27e89ad72` for the store and `c67e9f1498eeacaec47315fc9113022805a9ac28a2b9bdfdbd10fb4446554bdc` for the kernel.

The [separate cutoff check](WAVES.md#verification-boundary) covers the implication used in the longer prime-power test. The first native certificate covers the switch product and natural-number identities used by a sum/difference step. Full arbitrary-dimensional reconstruction, the analytic identities, and equivalence of machine code to the mathematical model remain outside that certificate. Their earlier proof records are archived above. There is no end-to-end compiler proof here.

## How to inspect a failure

- [Dropping 2](evidence/missing-two.tsv) makes the product interval end below the sum interval.
- [The small audit](evidence/check-three.tsv) contains both an incompatible set of probes and a case that fits all probes but predicts the last setting incorrectly.
- [The prime histogram](evidence/errors.tsv) has more total absolute error at order three than at order one, as do both [weighted endpoints](evidence/weighted-errors.tsv). A richer fit can perform worse on hidden readings.
- [The seven-axis audit](evidence/check-seven.tsv) distinguishes the simple sign product from the two mixed words. The [full trial set](evidence/all-modes.tsv) covers both signs for every possible high mask with a fixed nonzero magnitude and background.
- The Makefile damages the forecast, pairing fields, inverse, stream, support and assumed single-mode bounds. An unexpected exit makes the replay fail.

This experiment produces a worked example and a testable interface. It makes no claim to prove the Riemann theorem anew, construct a continuum gauge theory, reproduce an entire training run or establish a universal physical law.
