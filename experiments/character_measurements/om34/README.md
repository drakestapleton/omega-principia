# What Omega can verify about a disappearing wave

When an answer is close to zero, the inputs might all be tiny. Or two large numbers might almost cancel. At the [first thermal minimum](../sm121/thermal/README.md), the opposing real sums were 447,970,405,988,522 and 447,970,405,978,095 units. The difference was 10,427. Those three integers describe the calculation more fully than a rounded “zero.”

**OM-3** keeps the contributions separate. **OM-4** records what a receiver can legitimately infer from them. The native Evidentia kernel checks the mathematical terms behind the addition rule.

## Two statements with different evidence

| Claim | Evidence | Limit |
| --- | --- | --- |
| Adding two four-channel witnesses preserves the sum of their total masses. | [Channels.om4cap](Channels.om4cap), [128-byte capsule](Channels.om4c) and [native proof](proofs/Channels.omev2), tier 2 | The model uses naturals. The executable checks up to 32,640 units of combined mass per digit plane. |
| The particular sweep produced the recorded readings at 288 points. | [Samples.om4cap](Samples.om4cap) bound to [grids.tsv](../sm121/thermal/evidence/grids.tsv), tier 1 | The sweep assumes the critical line. It certifies neither a zero in an interval nor an assertion about all zeros. |

The arithmetic capability is the one supported by the stock W4 lowerer. Its standalone demonstration adds two fixed witnesses. A successful demonstration alone cannot tell us what happened in any of the 42 matrix packets. The experiment uses [a separate receiver](receiver.om) for those.

## What gets checked

1. **Start with an empty environment.** The native store builds the natural-number and arithmetic library followed by the sign, cutoff, digit, thermal and [channel statements](proofs/Channels.evp). The independent Omega kernel type-checks 68 declarations, including [47 theorems](proofs/goals.txt), with the no-axiom flag. It must reproduce root `97d288b3ca36445a05038e514bfda02b699dc4a80edfa6a4deb2acef0648241e`. The stored proof file has SHA-256 `7774da37d1a1484a25a7a56209fac216c6ae8e02f93b7433e530e745ec1044a8`. [Dropping a unit of truncation](proofs/Loss.evp) leaves net unchanged and violates total mass. The kernel rejects the proposed equality with exit 76.
2. **Check what the capsule names.** The receiver recomputes SHA-256 in Omega over the exact text, binary and certificate. It checks the digest in the text and bytes 40 through 71 of the binary against the proof. The statement digest for `Channels.addTotal` is pinned too. In a negative test, the stock schema and binary checks accepted a well-formed record with the wrong proof digest. The receiver rejected the substitution with exit 61. The receiver relies on the prior kernel run to establish the theorem.
3. **Read every result word.** Each output is a dot product with 128 signs. The receiver builds the signs recursively from four quadrants. Starting from each raw word it recovers the plane, column and row. It requires each coordinate to occur exactly once. It splits the input into signed bytes, adds the first and last 64 contributions as separate OM-3 witnesses, then uses the original `w4_add_globals`, `w4_total`, `w4_net` and `w4_tension` routines. The receiver encodes the expected binary32 word using integer shifts. All 55,296 words in every packet must match, including the zero encodings.
4. **Reconstruct both sides of the wave.** The thermal adapter restores each rounded block from three signed base-one-million components. It separately recovers the sum from the output words, then requires equality with the net of its positive and negative block counts. Wider totals use checked 64-bit arithmetic. The 32,640 limit applies to each addition of two half-plane witnesses. The wider sums have a separate bound.
5. **Test the evidence boundary.** The stock OM-4 checker rejects promoting measurements to a proof (73), claiming a 289th sample (74), exchanging one retained property for another (73), self-certification (76) and an incomplete schema (72). The empirical text and data are independently hashed and checked in Omega. The measurements are never sent to the W4 example lowerer.

## Read the logs

- The full [Mac replay](evidence/AppleFull.txt) and [Linux replay](evidence/LinuxFull.txt) ran from copies with the previous proof sources omitted. All active calculations and proof checks run in Omega.
- [Apple Silicon](evidence/Apple.txt) and [Linux AArch64](evidence/Linux.txt) agree on the proof, capsule, all output words and reconstructed counts. The Linux log also records the original OM-3 and OM-4 tools, their failure cases and the compiled addition example.
- [Witness rows](evidence/witness.tsv) cover one basis packet, 29 packets from the list of zeta zeros and 12 from the thermal sweep. Each row gives the packet, hardware verdict for this CPU replay, OM-3 outcome, word count, summed positive, negative, algebraically rejected and truncated masses, summed lesser mass of each opposing pair, largest single-plane mass and number of exact cancellations with nonzero mass. Rejected and truncated masses are zero in the digit arithmetic. The earlier floating-point approximation is outside this model.
- [Balance rows](evidence/balance.tsv) follow the order of the 288 grid points. Each row holds the zero-based slot, then the positive mass, negative mass and signed net for each of the real and imaginary components before normalization. These integers use units of $10^{-15}$. Rows 270 and 282 contain the two final centers.

This is a host replay of the SM121 instruction sequence with `verdict=NOT_RUN` for hardware. The proofs contain no claim about the compiler, physical execution, contour shifts, floating-point roundoff or the full Riemann theorem. The identities for two weights help interpret [a finite transfer operator or a pair of token scores](../LESSON.md). They do not determine the continuum mass gap or how training will proceed.

## A second use of OM-4

[Five Riemann exercises](five/README.md) have a separate record for the exact logical implications. One handles the choice between a missing answer and an assigned zero. Another shows how a bound for a zero and its reflection forces equality. The full `make native` target rebuilds these terms and tests a valid proof substitution.

## Replay

Use absolute paths. The first path supplies the OM-3 and OM-4 tools and shared SHA-256 source from `omega-mv` at `619f2b1481dd5931717672326db9e995eec6d55b`. The second supplies `omega-evidentia` at `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. The Makefile checks the specific source digests. The Linux profile tools use the seed shipped with that revision. The experiment program uses the earlier seed in the [main instructions](../README.md).

From the parent experiment directory on Apple Silicon, with the local Omega compiler installed, run

```sh
export MV=/absolute/path/to/omega-mv
export EV=/absolute/path/to/omega-evidentia
make -C "$EV" native-macos
make native
```

On Linux ARM64 set the same two paths and the absolute path to the experiment compiler, then run

```sh
export OMC=/absolute/path/to/6c562dd1/seed/out/omc
make -C "$EV" native OMC="$MV/seed/out/omc"
make native LIMIT="timeout 90"
```

To rebuild only the model proofs, `make proofs` in the parent directory needs the native Evidentia tools. After a full replay, `make -C om34 check` repeats the certificate, binding, data and negative tests. Linux also supports `make -C om34 stages` for the canonical profile programs. Every command here is CPU-only. The full parent target builds and runs the same Omega program on each host, with an explicit target line and ad hoc signature on macOS.

Drake Stapleton requested the OM-3 and OM-4 checks. OpenAI Codex wrote the new receiver, proof terms, tests and report using the project’s existing native kernels.
