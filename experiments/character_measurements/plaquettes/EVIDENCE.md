# What the seven squares establish

[Read the example](README.md) · [Original plan](PLAN.md) · [Encoding amendment](RADIX.md) · [Matrix and precision checks](TRACE.md)

The [original](plan.pin), [amended](radix.pin) and [follow-up](trace.pin) hashes preserve the order of this investigation. They are local records. The follow-up computations use the same cases. The alternative is deliberately constructed so a labeled measurement can expose it. This is a finite existence example with exact known answers.

## One run from sources

Use [the native prerequisites](../om34/README.md#replay) and absolute paths for `MV` and `EV`. On Linux also set `OMC` to the pinned compiler. The Makefile expects GNU Make, bash, shasum and a timeout command. Where the outer process already supplies a time limit, set `LIMIT=`. Run the following in this directory.

```sh
make -s check
```

Each invocation uses a fresh directory. The [Makefile](Makefile) has the exact arguments for every program. `make -s proof` repeats the kernel checks alone. `make -s inspect` additionally requires omega-inspector. The active checks use Omega throughout. The host assembles source, launches programs, signs Apple binaries, checks digests and supplies bad inputs.

- [Mac replay](evidence/Mac.txt) and [Linux replay](evidence/Linux.txt) both include the strict inspection of 15 assembled units, compiler and executable identities, kernel output, observations, failed controls and final comparisons. On Mac the kernel itself reports its digest as unavailable. The log includes the hash computed directly from the binary before launch.
- [Parent inputs](parent.sha256), [assembled units](assembled.sha256), [pinned Linux builds](linux.sha256) and [expected outputs](outputs.sha256) give the reproducible identities. The ten local units include both encodings of Signals. [Compiler records](evidence/Compiler.txt) pair the assembled source and Linux output with each Omega MCP reply. The other five units come from the parent experiment.
- The Linux compiler matches the harness pin `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. Mac prepends `target a64macos`, compiles with `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` and ad hoc signs each output. Both hosts reproduced the same HTML, tables, integer packet results and evidence stream.

## Read the tables

All tables use tabs. A mask has bits 0 through 6 for A through G. Counts and sign sums share denominator $Q=4^{22}=2^{44}$. The labels are permuted and the rows interleaved deterministically. Rows 12 and 36 are the strip in its original labeling. Rows 24 and 48 give the fork in its original labeling.

| File | Contents |
| --- | --- |
| [full](evidence/full.tsv) | Row number followed by the 128 counts for changes 0 through 127 |
| [direct](evidence/direct.tsv) | Row number and 128 signed sums, indexed by mask |
| [pairs](evidence/pairs.tsv) | Row number and only the 29 masks of size at most two, in increasing numerical order |
| [forecast](evidence/forecast.tsv) | Row number, recovered graph and all 128 predicted numerators |
| [key](evidence/key.tsv) | Independent graph from the named shape, then the two exchanged masks in decreasing order of their original means, or two zero markers |
| [scores](evidence/scores.tsv) | Row, graph, matching row, masks with a decrease and increase, then numerator and denominator pairs for predicted mean, observed mean and difference at the decreased mask. Zero fields mark no exchange. |
| [totals](evidence/totals.tsv) | Rows, lower readings, withheld readings, differences, exact rows, altered rows, sorted agreements, distinct graphs and matched swaps |
| [hist](evidence/hist.tsv) | Row and multiplicities of eigenvalues $2^{-b}$ for $b=0$ through 22 |
| [mass](evidence/mass.tsv) | Row, time, highest occupied exponent, exact numerator, positive denominator, truncated quotient and nonzero remainder flag |
| [decimal](evidence/decimal.tsv) | Number of checked quotients and number of places after the decimal point |

[Recover](Recover.om) sees the restricted table only. Bit $7i+j$ of the graph marks adjacency for $i<j$. It checks connectivity and six edges. If $S$ has $e$ internal edges it predicts $2^{-(4|S|-2e)}$. [Grade](Grade.om) matches rows by graph and residuals and compares sorted values. Only then does it consume the key, constructed independently of link numbering. The key table begins with the row number.

[Matrix](Matrix.om) builds every 128 by 128 matrix and checks positivity, symmetry, row sums and every component of the action on the complete orthogonal character basis. [Mass](Mass.om) accumulates ordered off-diagonal and diagonal terms separately. It scales both by the same power of two to form the integer ratio. [Bounds](Bounds.om) reconstructs it independently in base 10,000, cross-multiplies the two ends of each decimal interval and checks the remainder flag. [Panel](Panel.om) produces the data for the two controls in the page. The browser selects precomputed values.

## Two levels of evidence

1. [Loops](Loops.om4cap) has tier 2 for [14 added theorems](proofs/Loops.evp). The [native proof object](proofs/Loops.omev2) has 63 declarations and [43 theorem statements](proofs/goals.txt), including 29 shared ones. Evidentia verifies root `b4bf84699e2c5ffbfa4697f608fbce81bc042e0da3e263c458f01e388ad068cc` with no declared axioms. In particular, `Loops.trace` permits any natural power given a transposition and a common remainder. `Loops.noReadout` rules out assigning both 4 and 1 to equal observations, using units of 1/1,024. Its premises matter. The kernel does not derive the actual matrices or the full spectral argument from the program.
2. [Cases](Cases.om4cap) has tier 1 for [48 recorded outcomes](evidence/scores.tsv). Linux rebuilt the profile checker and executor, checked both profiles, reissued the [proof](Loops.om4c) and [case](Cases.om4c) capsules and verified their bytes. It rejected a promotion, self-certification and an overlarge domain. Both hosts checked the association of all records using [Attach](Attach.om). The 768,631-byte input in Make target `bind` has SHA-256 `3f7ca34a05c995b25b355503b71ab76509e6929037e96ab195ed6a0e98a6f83c`.

The kernel rejected a [wrong local value](proofs/Local.evp), a [duplicated term](proofs/Duplicate.evp) and a [missing sign](proofs/Unshared.evp) with status 76. Other controls include malformed inputs, the full table in place of pairs, a changed edge, a changed triple, a perturbed matrix, incorrect decimal information, the wrong capsule and a substituted reply. Both raw logs include the expected outcomes.

## Host packet and earlier failures

[Signals](Signals.om) checks counts directly and splits each row into three digit columns for the shared 128 by 144 calculation. The [first layout](evidence/original.tsv) gave an empty low digit. The [revised layout](evidence/activity.tsv) uses base 131,071 and all 6,144 values in each place are nonzero. Both layouts give the same signed sums as the unsplit calculation and invert to the same counts. The [first](evidence/first-channel.tsv) and [revised](evidence/channel.tsv) OM-3 witnesses account for 55,296 words each, with zero rejected and truncated mass. Both use [the parent channel contract](../om34/README.md). Every packet here is a CPU replay. No target in this directory submits a hardware request.

- The [first](evidence/First.evp) and [second](evidence/Second.evp) proof attempts failed the kernel. See the [first log](evidence/proof-attempt-1.txt), [second log](evidence/proof-attempt-2.txt) and [two](evidence/isolated-1.txt) [isolation records](evidence/isolated-2.txt). Expressing the link weights as repeated addition allowed the elementary identities to check.
- The [first scan](evidence/initial-scan.txt) caught declarations after a function. The [first exponent control](evidence/first-exponent.txt) reached a loop bound. An explicit range check now rejects it at input. The [panel diagnostic](evidence/panel-diagnostic.txt) records the rejected spelling of a local variable. The three [source identities](evidence/history/earlier.sha256) correspond to changes from the final assembled source to the earlier [Samples](evidence/history/Samples.diff), [Matrix](evidence/history/Matrix.diff) and [Panel](evidence/history/Panel.diff).
