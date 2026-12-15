# What a measurement can hide

**Seeded Omega programs let you run the same question on prime numbers, thermal radiation, matrices and model scores. What survives when you keep only part of the data?**

Try this before opening a proof. Two boxes contain numbers. You can ask for the total, then for the sum of the squares.

| Box | Numbers | Total | Squares | Cubes |
| --- | --- | ---: | ---: | ---: |
| A | 6, 5, 1 | 12 | 62 | 342 |
| B | 7, 3, 2 | 12 | 62 | 378 |

Any calculation using only the first two answers must give the same result for A and B. The third answer tells them apart. This is a practical way to choose a new experiment. Construct two explanations that agree with every reading so far, then look for a reading on which they disagree.

[Start with the physics and the primes](LESSON.md) · [Input formats and mathematics](METHOD.md) · [Evidence and limits](EVIDENCE.md)

## Could even an infinite list of totals miss the answer?

In [Seven squares and a missing label](plaquettes/README.md), two rules for changing squares give exactly the same chance of returning to the starting pattern after any number of steps. The average sign for A, B and C together is 1/256 under one rule and 1/1,024 under the other. This time, asking for another total cannot help. The measurement must keep track of which squares it refers to.

## Can a heat curve tell us where to look?

[Try the search](sm121/thermal/README.md). A wave that repeats when you multiply the frequency can almost cancel against a particular combination of two thermal spectra. Starting with heights 1 through 24, Omega followed the deepest two dips to 14.13472514175 and 21.02203963875. Both agree with an earlier calculation to nine decimal places. [OM-3 preserves both sides of each sum](om34/README.md). You can see how much disappeared when the two sides cancelled.

## Can the zeros tell us where the primes are?

[Read prime powers from the zeros](WAVES.md). Omega found 16,384 heights and used them to estimate the jumps in a weighted count. An average of cutoffs found all 340 prime powers through 2,048 with zero false alarms. Apply exactly the same test to the next 2,048 integers and 167 false alarms appear. Two particular integers show why simply changing the threshold cannot repair the longer run.

[Between two primes](resolution/README.md) asks why 10,938 looks like a prime power. With 32,768 heights and a way to estimate what each neighbor contributed, Omega kept all 546 prime powers on the next 5,120 integers and cut false alarms from 1,972 to 411. The first one left is exactly halfway between two primes. [Generate the interactive guide](resolution/REPLAY.md) with `make -C resolution check`.

[The missing power of three](resolution/steps/README.md) follows the same readings through 20,480. A longer reconstruction corrected 1,539 mistakes on another 5,120 integers and introduced five. The new method missed 19,683, even though its estimated list reproduced the reading there more closely than the true list. Use `make -C resolution/steps check` to compare the fit over one reading or many.

[What brought 19,683 back?](resolution/steps/bands/README.md) A second set of frequencies favored the arithmetic answer at all 143 earlier errors with complete neighborhoods. On the next 10,240 integers the combined readings found all 1,011 prime powers and gave 35 false alarms. Extending the measurements beyond the last point changed the result. The [repeated test](resolution/steps/bands/ENDPOINTS.md) and [numerical failure](resolution/steps/bands/RANGE.md) show why the boundary matters. Run `make -C resolution/steps/bands check` for the offline comparison.

[Recombine the zeros on SM121](sm121/README.md). Group the contributions into 128 blocks and add them with a matrix of signs. The first row keeps the original signs and all 4,095 decisions. The other rows ask how many prime powers we would recognize if we reversed half the blocks. Even the best of these 127 alternatives makes 1,031 mistakes. The SM121 hardware status is `verdict=NOT_RUN` in this replay.

## Run it

For the full CPU replay use `make native` with [the pinned Omega sources](om34/README.md#replay). To rebuild only the model certificates, use `make proofs`. To try just the first two programs, follow the short examples below.

On an Apple Silicon Mac with the seeded Omega compiler at `~/.local/bin/omc`, run these commands from this directory.

```sh
make mac
make check
build/characters count < examples/weights.tsv
printf Z | build/observations
```

On Linux ARM64 use the harness compiler from `omega-mv` commit `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8`. The build checks its SHA-256 before compilation.

```sh
make linux OMC=/path/to/seed/out/omc
make check
sha256sum -c evidence/replay.sha256
```

For an independent byte comparison on macOS, use `shasum -a 256 -c evidence/replay.sha256` after the checks. Verify the saved source and evidence with `shasum -a 256 -c experiment.sha256`. The checks need no network or model files. All numerical work in these three programs uses seeded Omega. The Makefile builds them, runs them and compares their outputs. The independent proof and data checks have [separate instructions](EVIDENCE.md).

For the zero search and arithmetic reconstruction run `make wave-mac` on the Mac or `make wave-linux OMC=/path/to/seed/out/omc` on Linux, then `make wave-check`. The [full instructions](WAVES.md#reproduce) include the optional external data checks.

## Five questions you can ask

| Question | Run | What to inspect |
| --- | --- | --- |
| Can heat be calculated from primes? | `printf Z \| build/observations` | The last four columns enclose the same dimensionless integral by a sum and a prime product. |
| Where does the signal first give a false alarm? | `make wave-check` | Compare the first wrong prediction in [the averaged run](evidence/waves/taper-misses.tsv) with [the scores](evidence/waves/taper-scores.tsv). |
| Do seven yes/no tests identify the primes in a pair? | `build/characters transform < examples/seven.tsv` | Rows 3 and 4 agree on every single test. The joint result at mask 3 changes sign. |
| Can half the measurements predict the rest? | `build/characters verify < examples/seven.tsv` | Row 6 has one hidden interaction. Seven additional readings suffice for all 57 remaining settings. Rows 7 and 8 reject this explanation. |
| Does a concentration score tell you the winner? | `build/characters count < examples/weights.tsv` | Rows 3 and 4 exchange two labels while preserving the score. |

The same counterexample can be viewed in three switches. The first two rows of [the small data](examples/three.tsv) agree wherever an even number of switches is on. One stays at +1 everywhere. The other flips sign every time a switch changes. Build the elementary forecast from just the even readings.

```sh
build/characters even < examples/three.tsv > build/even
build/characters predict < build/even > build/pred
paste examples/three.tsv build/pred > build/joined
build/characters grade < build/joined
build/characters probes < examples/three.tsv > build/probes
build/characters infer < build/probes
build/characters verify < examples/three.tsv
```

The forecast process receives no hidden values. The last command uses the whole table to check the assumption. Rows 3 and 4 in that example illustrate a second trap. Even after adding the probes, the two rows agree everywhere measured. The remaining value is 15 in one case and 16 in the other. A plausible completion can still be wrong.

## What has been checked

The [OM-3 and OM-4 checks](om34/README.md) separate exact arithmetic from measurements. The 68-declaration library starts empty and requires zero axioms. The receiver checks every output word against a separate integer evaluation and binds the addition rule to the verified proof. The thermal grid has its own empirical record. [Evidence and scope](EVIDENCE.md) includes the earlier records and the limits of each check.

Try [five short Riemann exercises](om34/five/README.md). One permits a zero denominator. See how changing the division convention affects the claim and why the limiting value needs a separate argument. The exercises have their own native certificate and five failing controls.

The finite arithmetic example studies an ingredient of one Riemann proof. The matrix examples are finite products in SU(3). The pairwise score example uses synthetic logits. None establishes a continuum field theory or a law of model training.

Drake Stapleton posed the cross-domain question. OpenAI Codex wrote and tested the programs, examples, independent checks and explanatory text for this experiment.
