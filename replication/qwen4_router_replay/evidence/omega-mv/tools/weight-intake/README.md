# Omega weight intake

Read a local checkpoint, find related token rows and save the observations in a new offline Cortex log. The reader opens the checkpoint read-only. The tool has no network client. No GPU or model server is needed.

## First run

From the repository root on AArch64 Linux, with the seeded compiler built, run

```sh
make -C tools/weight-intake check inspect
intake=build/weight-intake/a64linux/weight-intake
"$intake" auto "$MODEL_DIR" ./intake.cx
```

On Apple Silicon, use `make -C tools/weight-intake TARGET=a64macos check inspect`. The default compiler is `$HOME/.local/bin/omc`. Make signs the Mac executables ad hoc and writes them under `build/weight-intake/a64macos/`. Either target accepts an explicit `OMC`. The tests generate synthetic sparse files in a fresh build directory. They need a filesystem with sparse-file support and display the scratch path.

Set `MODEL_DIR` to a stable, trusted local model directory. The Qwen4 profile expects the 33-shard Qwen4-35B-A3B-FP8 layout with `tiktoken.model`. For other architectures start with `catalog` or `directory`.

## Choose how to start

| Command after `weight-intake` | Input | Result |
| --- | --- | --- |
| `map FILE` | One Safetensors file | Tensor names, types, shapes, ranges, data base and SHA-256 of the header bytes |
| `catalog DIR` | Sharded directory | One verified placement per index entry, including absolute byte addresses |
| `compare OLD NEW` | Two Safetensors files | Exact payload differences by tensor name, even if offsets moved |
| `directory DIR NEW_LOG` | Sharded directory | New Cortex log with the placement directory |
| `peaks DIR` | No stdin | Four automatic probes and their nearest input rows |
| `neighbors DIR` | One to four literal lines | Nearest input rows for each seed |
| `auto DIR [NEW_LOG [SNAP]]` | No stdin | Discover probes, expand, run interventions and emit the graph |
| `discover DIR [NEW_LOG [SNAP]]` | One to four literal lines | Expand these seeds and emit the graph |
| `book DIR NEW_LOG [SNAP]` | Literal lines | Place exactly the requested probes beside the complete directory |
| `words DIR` | Literal lines | Exact tokenizer ranks, one per line |
| `explain DIR [SNAP]` | Literal lines | Ordered top eight, intervention counts, byte examples and evidence digests |
| `digest DIR [SNAP]` | Literal lines | Graph rows for routes and interventions |
| `routes DIR [SNAP]` | Token IDs | Eight rows per input, including score bits, normalized mass and ninth place |
| `cortex DIR [SNAP]` | Token IDs | Graph rows for routes |
| `raw DIR [SNAP]` | Token IDs | Binary pre-router states, all router scores and token IDs |
| `signs DIR [SNAP]` | Token IDs | Per-input summaries and all nonempty intervention masks |
| `delta VERIFIED_ROWS` | Candidate graph rows on stdin | Exact new records, or an error for conflicting IDs |

To preview the discovery step, supply a literal per line. A leading space is part of the token.

```sh
printf 'spin\nbit\nelectron\n' | "$intake" neighbors "$MODEL_DIR"
printf 'spin\nbit\nelectron\n' | "$intake" discover "$MODEL_DIR" ./neighbors.cx
printf 'spin\n spin\n' | "$intake" explain "$MODEL_DIR"
```

Without `NEW_LOG`, `auto` and `discover` stream graph rows to stdout. With `NEW_LOG`, they include the full directory, add physical links, and print a count on success. Choose a fresh path, never a running service's log. Logs and optional snapshots use exclusive creation with mode 0600. A failed write can leave an incomplete file. Treat a nonzero exit as failure even if some output exists.

## What the decoder measures

1. The reader joins `model.safetensors.index.json` to each referenced shard. It checks the index total, unique names, supported types, dimensions, byte widths and exact payload coverage. Ends are exclusive. A header digest identifies the structure. Pin the model release separately with whole-file checksums when reproducibility requires payload identity.
2. Discovery visits every ranked, nonzero BF16 input embedding. The automatic probes are the largest squared norms in four rank bands, with band number `floor(4 * rank / vocabulary_size)`. This is a deterministic sampling rule. A large norm does not establish importance. A band with no usable probe fails. Padded rows without a vocabulary entry are outside this search.
3. The scan computes binary64 cosines in component order, accumulating up to four queries in one pass. It excludes only self and zero vectors, keeps at most eight neighbors, and prefers lower token IDs on exact ties. Score digests cover the vocabulary hash, selection mode, query identity, row address and complete score column, including self and a sentinel of -2 for zero vectors. `peaks` and `neighbors` preserve the bytes as base64 when a token fragment cannot be displayed as text. Shared spelling, punctuation and related use can all give high scores. A neighbor is not a semantic definition.
4. Distinct inputs share the same projection reads. Each starts at position zero, with empty history. This profile computes the state before the first mixture-of-experts router and all 256 raw scores. It uses the BF16 path in this model, binary64 accumulation and the local math unit. The reported mass is a softmax over the selected eight only. This path stops before expert execution, later layers and vocabulary logits. It cannot predict the answer to a prompt.
5. For each input, the intervention sweep considers the high sign bit of every one of the 256 by 2,048 router coefficients. A one-coefficient edit can move only its own row's score. First place and membership are compared against the first and eighth of the other rows. The screen subtracts twice the saved product. Every flagged result and every candidate within 1e-8 of either boundary is re-evaluated in the original order from its saved prefix. The code checks the unedited row bit for bit. It refuses non-finite values, products or baseline partial sums outside the open interval (-128, 128), excessive replay disagreement, or more than 1,048,576 exact confirmations in a request. This is a guarded numerical calculation. The proof files do not certify IEEE arithmetic or the screen's error bound.

## How to read the records

Token input accepts 1 to 64 unique IDs from 0 through 248319 separated by ASCII whitespace, or 1 to 64 distinct literal lines of 1 to 192 bytes. The combined request holds at most 8190 bytes. Literal lookup matches the tokenizer's exact byte records, with LF or CRLF line endings. It never guesses a multi-token split. Discovery accepts at most four seeds. It validates unique canonical base64 records and contiguous ranks. A selected record longer than 192 bytes is unsupported.

`raw` has one headerless record per input in request order. Each contains 2,048 binary64 state values, 256 binary64 scores and one unsigned 64-bit token ID. All words are little endian. In `signs`, each S row describes one slot. Each F row names the expert, column, zero-based address of the sign byte, affected count and two unsigned decimal masks. Bit i refers to input slot i, including bit 63. The sign is bit 7 of that byte. First and membership changes can coincide, so count their union once.

A graph row has a tag and six tab-delimited fields. E carries ID, class, name, alias, content and evidence hash. C carries ID, subject, predicate, object, evidence and hash. In a new `CXLOG001` log, `wfield1end` is the first index row. Ordinals are local to that book. Content-derived IDs distinguish router rows, input observations and sign responses. `reads_input_row`, `names_readout_row` and `uses_router_row` connect observations to the directory. `input_neighbor_N` records rank, cosine and population. `rank_N` connects an input to an expert. `tests_router_of` keeps the intervention separate from the observed route. An output address identifies a readout coordinate only. The log writer checks its CRC32C implementation, flushes and syncs frames, then installs and syncs the file magic last.

Use `delta` with previously read-back graph rows from the intended store. An empty result means the candidate rows were already present in that supplied file. This command neither contacts Cortex nor certifies delivery. It checks row structure and repeated IDs, with a combined limit below 16 MiB and at most 65,536 distinct IDs.

## Reusing calculations

```sh
printf 'spin\n spin\n' | "$intake" digest "$MODEL_DIR" ./scratch.omw > first.tsv
printf 'spin\n spin\n' | "$intake" digest "$MODEL_DIR" ./scratch.omw > repeat.tsv
cmp first.tsv repeat.tsv
```

Keep the snapshot private. It contains model bytes and intermediate states. Omit it for a fresh run. A non-book command creates a missing snapshot once. Book commands only read existing snapshots. Existing snapshots are never updated in place. Version 1 saves routes. Version 2 also saves the sparse intervention outcomes. Use `digest`, `explain` or `signs` to create version 2.

Reuse requires a trusted local snapshot from the same implementation and arithmetic contract. The result payload has a checksum. This is not authentication. The tool compares the shared tensors, the selected embedding bytes and each router row against the snapshot. A changed upstream input forces recomputation. A changed router row is rescored. An unchanged row's sign tests survive a router edit only when at least nine unchanged experts strictly outrank all edited experts both before and after the edit. Removing one tested competitor then leaves eight. If this test fails the tool rescans the token. Search always reads the current vocabulary and embedding rows. Reuse counters go to stderr.

## Bounds and qualification

The generic reader supports a bounded subset of Safetensors and index JSON. It requires printable unescaped ASCII metadata strings, simple shard basenames ending in `.safetensors`, rank at most eight, at most 32,768 tensors per shard, 2,048 shards, 131,072 index entries and 16 MiB per header or index. Supported types are listed in `fields.om`. Book names are limited to 512 bytes and the directory estimate to 50 MiB. Use a directory you control, including its links. `compare` requires matching tensor names, dtypes and shapes. A moved but equal tensor reports zero changes.

Errors include 64 for arguments or input bounds, 65 to 70 for file, format or output errors, 71 for profile mismatch, 72 for snapshot errors, 74 for incompatible mappings, 75 for invalid numerical inputs, 76 for malformed graph rows, 77 for a conflicting receipt, 78 for vocabulary errors, 79 for intervention bounds and 80 for book errors.

The Makefile assembles seeded OM-2 with the repository SHA-256 and math sources, retaining their notices. The executable and synthetic fixture use Omega. Make only builds and runs tests. `inspect` also scans the final section separately for inspectors with a 256-function table.

`Panel.lean` and `Intake.lean` check the abstract order, reuse and indexing rules. Run each with Lean 4, inspect the printed axioms and check that each corresponding `Invalid.lean` file fails on its false claims. The two `.espec` files describe linear arithmetic obligations for the native Evidentia kernel. None of these models proves the parser, compiler, numerical implementation, checkpoint contents or an interpretation of a token.

### Proof checks

For the two positive files, Lean 4.36.0 checked 30 theorems on AArch64 Linux and Apple Silicon. The union of the printed axiom lists and the results from the two intentionally false companion files are recorded below.

```text
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: 14 rejected (6 Panel, 8 Intake)
```

The native Evidentia kernel checked seven linear bounds in `Panel.espec` and nine in `Intake.espec` with no axiom opt-in. Both dual checks with Lean rejected a modified goal. In `Intake.espec` the rank-band bound supplies an explicit Farkas certificate because the automatic search stops at multiplier three.
