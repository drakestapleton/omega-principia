# Shortest nonzero walks and single-edge omissions in OM4D02

M. Drake Stapleton, [ORCID 0009-0002-6890-7111](https://orcid.org/0009-0002-6890-7111)

Download `02-OM4D02-Replication.zip`, extract it, and work in its root. The first two files are the article and its TeX source. Use a local seeded Omega compiler on arm64 macOS or Linux, or on x86-64 Linux. For offline use set `OMC` to the absolute path of the local compiler. The script checks for an installed compiler first. If none is present it can fetch a pinned release. No graph service, model, private data or GPU is required.

```sh
shasum -a 256 -c FILES.sha256
sh verify_node.sh --om4d02
```

Expect `OM4D02_REPLAY_PASS` and the capsule SHA-256 below. This mode calls no attestation or publication service. On hosts with GNU coreutils, `sha256sum -c FILES.sha256` is equivalent. The manifest in the ZIP covers its files. The separate Zenodo `SHA256SUMS.txt` covers the top-level downloads including the ZIP.

The graph reader, solver and proofs are from `omega-principia` revision `4d732ad26b8467e20e37e22a3aaab99b2b0b74cb`. This archive adds a standalone enumeration, witness, publisher, manuscript and replication logs. The top-level TeX file is the same source as `paper/om4d02_obstructions.tex` in the release repository.

## Inspect the graph

```sh
d=replication/om4d02_obstructions
sh run_collider.sh --om4d02 "$d/ring.om4d2" > replay.json
cmp replay.json "$d/ring.json"
sh run_collider.sh --om4d02-control > control.json
cmp control.json "$d/control.json"
```

The public ring has ten vertices and seventeen pair records. Its separate triple imposes no pair constraint. Each forward step adds a residue modulo four, each reverse step subtracts it. A common labeling would force every closed walk to have sum zero. The shortest obstruction has ten steps and sum two. Exactly records 1, 2 and 10 work as single omissions, with one normalized solution apiece. This is a consistency result about the stated records. It cannot decide which claim should be changed.

The witness fixes the first vertex to zero and checks all 262,144 assignments to the other nine. The independent sign-table control checks all ordered tables through four rows. Exactly 48 of the 4,096 four-row tables have balanced, pairwise orthogonal columns. Each has triple sum 4 or negative 4. The separate eight-row example in Lean rules out extrapolating this to arbitrary row counts.

## Check the proofs

Use Lean 4.36.0 with its standard library. The Lean files are standalone. Lean uses zero-based record indices. The executable uses one-based record IDs.

```sh
lean -DwarningAsError=true proofs/Om4d02Obstructions.lean
lean -DwarningAsError=true proofs/Om4d01Mind4dLaw.lean
evidentia_frontend emit proofs/Om4d02Obstructions.espec replay.omev linear.lean
cmp replay.omev proofs/Om4d02Obstructions.omev
evidentia_kernel --verify replay.omev
```

The first file proves the cut criterion, height bound, ring example and parity statements. It contains 23 audited public theorems, including four controls for broken models. The second file preserves the earlier OM4D01 model with 86 audited public theorems, including seven controls. Seven private helper theorems in that file are outside the count. Its original 43 core checks are in `legacy-core.log`. The companion model supplies context. It is separate from the proof about the new ring.

The native Evidentia tools must be on `PATH` for the last three commands. `linear.lean` is the generated translation of the linear obligations. It is separate from the two standalone developments. The Evidentia kernel checks nine linear obligations without axioms. The log `evidentia.log` gives the kernel and proof hashes. The inductive and connectivity arguments remain in Lean. Neither proof checker verifies the reader, compiler, search implementation, finite enumeration or any live database. To exercise the deliberately false Lean examples, copy `reject.lean.in` from the replication directory to `reject.lean` and run `lean reject.lean`. Expect a nonzero exit and three rejected statements. See `rejections.log` for these and the false lower bound of eleven.

## Audit the capsule

```sh
omega-inspector verify-capsule paper/om4d02_obstructions.omp --json
omega-inspector inspect replication/om4d02_obstructions/chain.jsonl --json
```

* Capsule SHA-256 is `7504594b541c78f16803bd379d08301cc93a851e59e34ee21d76f08d1d47fa6d`.
* OMH08 is `0xf653d8a80c2712a5`, a Horner checksum over both output words of every stage. The final stage digest is `0x3f7d4a72ff9c5dcc`.
* The 32-byte header is followed by ten 64-byte frames, one per stage. Each stage uses two fixed 64-bit words. Each successive pair of stages uses one SHA-256 digest, in order from the OM4D02 Lean proof, the Evidentia proof, the binary graph, the graph result and `INPUTS.sha256`. Those last three files are in the replication directory. These replay identifiers are lossy. The capsule checks stage integrity and reports the theorem counts as metadata. Run `shasum -a 256 -c replication/om4d02_obstructions/INPUTS.sha256` from the root for the independent file checks.
* The `verified-*.log` files name the compiler builds. Apple Silicon, Spark and Pi 5 are physical hosts. All three ran the full verification script. The pinned Spark rerun is the same physical machine. The x86-64 component checks used QEMU on Spark. See `qemu.log` for the reader, graph and control. The deliberate bad input prints `OM4D02 discovery control failed` and ends with the expected status 76. See `verified-qemu.log` for the witness, capsule and TeX, Zenodo and CFF projections. A one-bit alteration must produce exit 61 and no projection. The structural negative control at stage index two returns 62 in the independent verifier.
* The six witness controls mutate the capsule. The fifth sets the Lean placeholder flag in the metadata. The actual Lean checks are separate commands above. The physical runs check bit agreement. The ten-event trace checks stage order. The proof files and the finite replay carry the mathematical argument. The discovery log records a dry run before submission. The DOI and deposition state belong to the published record.

Read `docs/OM4D02.md` for the binary input, evidence filters and search limits. To typeset the paper again, run `tectonic 01-om4d02_obstructions.tex`. The PDF can vary with the TeX build timestamp. Compare the source and extracted text across builds.

The text and illustration are licensed under CC BY 4.0. Source files retain their stated licenses. I directed the integration of Mind4D with the mathematical discovery engine. OpenAI Codex developed the cut, height and sign-table arguments, wrote the programs and proof scripts, constructed the example, ran the enumeration and verification checks, and prepared the figure and manuscript draft.
