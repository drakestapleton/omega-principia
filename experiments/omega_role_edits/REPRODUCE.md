# Reproduce the Omega Coder weight edits

**Teaching a Looped Code Model to Write Arrays with a Closed-Form Weight Edit**
M. Drake Stapleton, AIEN, 12 December 2026

## Compile the LaTeX paper

The single source file `01-omega_role_edits.tex` uses the 10-point, two-column Principia article layout. No figures or external bibliography files are required. Run these commands from the download directory with a LaTeX installation that includes microtype, hyperref, amsmath, amssymb, graphicx, booktabs and geometry.

```sh
set -eu
mkdir typeset
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
for pass in 1 2; do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode \
    -output-directory=typeset 01-omega_role_edits.tex
done
```

The output is `typeset/01-omega_role_edits.pdf`. Tectonic also compiles the source. The published PDF was built with pdfLaTeX. Different TeX distributions can change the PDF bytes. Version 1.0.1 reformats the article and expands the replication appendix. The experiment, model files, measurements, proofs and Collider record are unchanged.

## Run from the public record

The full ZIP starts with the PDF and the LaTeX source. Extract it into a new directory and run `sha256sum --strict -c SHA256SUMS.txt` there. If you prefer individual files, download the record into one empty directory and keep the original names. You need no account, private repository, hosted model or API key. For a scripted download on Linux, set `id` to the numeric record number at the end of the version DOI, then run the following from that directory.

```sh
set -eu
curl -fsSL --retry 5 "https://zenodo.org/api/records/$id" -o record.json
jq -er '.files[].key' record.json >files.list
while IFS= read -r f; do
  case "$f" in *[!a-zA-Z0-9_.-]*|.*) exit 2 ;; esac
  curl -fLsS --retry 6 "https://zenodo.org/records/$id/files/$f?download=1" -o "$f"
done <files.list
sha256sum --strict -c SHA256SUMS.txt
```

Run as an ordinary user in a fresh AArch64 Linux environment. Use a filesystem with execution enabled, GNU coreutils, tar, sed, awk, grep, diffutils, a POSIX shell and zstd. Allow 32 GiB free disk including downloads and 8 GiB available RAM for sequential replay. Programs use Linux process creation and the grader uses a restricted execution environment. The full run is CPU only. Allow several hours on one core. Download time, wall clocks and peak memory depend on the host. The experiment used a shared DGX Spark. No GPU or online calls are needed after download.

```sh
sh reproduce.sh
```

This checks 30 checkpoint and seven study chunks, reconstructs both streams, verifies 1,182 payload files and the 2,176,678,144-byte CK05 checkpoint, then runs `replication/all.sh`. An existing replication directory stops extraction. Keep its logs and use an empty directory for another run. Expected final line follows.

```text
PASS 10 models, 9 edits and inverses, 21 runs, 504 answers, 2 proposals
```

## Short path to the working model

For a separate, shorter run start from the download directory **before** running the full command. This uses only the frozen parent and B3. It prints the complete function from the first page.

```sh
set -eu
sh reproduce.sh unpack
cd replication
sh build.sh
sh restore.sh A
sh restore.sh B3
(cd study && grep -E '  (frozen/A|experiments/B3.omc1)$' ../expected/models.sha | sha256sum -c -)
mkdir demo
ln study/experiments/B3.omc1 demo/student.omc1
cp data/merges4096.bin loop/bin/omega-student demo/
cd demo
./omega-student 5 'Add 13 to each of the first n elements of a in place.'
```

```text
note Add 13 to each of the first n elements of a in place.
fn solve a edit ulong 8 n ulong to void
for i ulong n
put a i add get a i 13
end
end
```

B3 is a research model. It emits incorrect programs, including valid code with the wrong semantics. Keep generated code in the restricted grader. Plain `./omega-student` lists the five supported signature shapes.

## What each stage establishes

All paths below are relative to replication. Each script expects fresh output paths. Read `all.sh` for ordering. The host scripts orchestrate compiled Omega programs. Source, frozen inputs, seed and reference results are included.

1. **Build.** The seed at `loop/bin/omc` has SHA-256 `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. It recompiles itself from `loop/src/omc.om` and the remaining 27 units from `loop/src` and `study/src`. Every executable must agree byte for byte. The RSI sources live under study. Deterministic practice and selection generators are replayed. The randomized test draws are frozen as exact task files. A fresh random draw is a new experiment.
2. **Restore.** Pack the unmodified master values with `loop/bin/pack`. The checkpoint includes the original optimizer state. Its SHA-256 is `628343886636e5023bdfb4cb0b9f49279448e0c0e1b58ca227a30140947ff7b5`. B1, H1, B2, B3, C, D and E apply to A. B4 and R4 apply to B3. The ten 1,243,815,976-byte images and nine reversible patches have independent identities in `expected/models.sha`.
3. **Grade and screen.** `regrade.sh` checks references, generates prompts, verifies the rejected first draw and its deterministic amendment, scores the archived answers and rebuilds the Collider input. `screen.sh` repeats the normalized text, instruction and executable archive checks. See `study/grade/screen*` and `study/followup/overlap`. Filtering in the primary and role panels uses these recorded exclusions. The supplemental and selection totals are unfiltered.
4. **Inspect and derive.** `traces.sh` replays each practice trace, the diagnostic comparisons, individual attention and neuron interventions, and both visits to a shared neuron. `derive.sh` solves the edits from those byte-checked traces, applies the two matched controls, compares the patches and packed models, restores every parent, and rejects an inverse on the wrong model. Read `study/CATALOG.tsv`, `study/MECHANISMS.md` and `study/followup/DIAGNOSIS.md` for the hypotheses, units and failures.
5. **Generate.** `replay.sh` uses the same decoder, tokenizer, two-line prompts, greedy decoding and 128-token bound. It hashes each arm before scoring. Every generated answer must match the archive byte for byte. Verdict columns 1 through 9 and 13 must match. Columns 10 through 12 are machine-dependent timings. Compare `runs/ARM` to the archived answer, metrics, assessment and verdict files. No repair, retrieval or solver participates in decoding.
6. **Replay selection.** `controller.sh` invokes the native two-attempt controller, checks both new patches, and compares its decisions to `records/decisions`. B2 loses two controls. B3 retains four and advances to candidate status only. Neither condition promotes a model. Source history for both studies is in `study/followup/role-wsp.bundle`.

## Verify the Collider independently

The small evidence check can run without model inference. In the download directory set OMC to an executable Omega compiler, for example `export OMC="$PWD/replication/loop/bin/omc"` after extraction on AArch64 Linux. Lean 4.36.0 is required only for proof verification. The following assumes AArch64 Linux. On x86 Linux prepend a line containing `target x86linux` to compiler input. On Apple Silicon use `target a64macos` and ad-hoc sign the output. The full neural replay is qualified on AArch64 Linux.

```sh
set -eu
"$OMC" <omsci_omega_role_edits.om >collider
"$OMC" <omsci_omega_role_edits_publish.om >emit
chmod +x collider emit
{ printf SEAL; cat scores.txt; } | ./collider >fresh.omp
cmp fresh.omp omega_role_edits.omp
{ printf VERI; cat fresh.omp; } | ./collider
printf TEST | ./collider
printf SHOW | ./collider >observed.txt
cmp outcomes.txt observed.txt
{ printf TEX1; cat fresh.omp; } | ./emit >fresh.tex
cmp fresh.tex 01-omega_role_edits.tex
lean -DwarningAsError=true OmegaRoleEdits.lean >checked.txt
cmp checked.txt axioms.txt
```

For the link back to execution, compare `replication/regraded/scores.txt` to `scores.txt` after regrading. The repository gate expects the Interplane checkout layout. The commands above work with Zenodo's flat layout.

Rows in outcomes.txt are zero-based. In order they are A B C D E, xA xB, original parent edit noise, baseline diagnostic, A1 A2 B1 H1 B2 B2b B3 C1. The first five are C5, B3, SGD, B3 plus SGD and random respectively. The next two compare C5 and B3. Role comparisons use B3 as the reference. The last eight runs use their corresponding unedited selection reference. Each scores.txt line contains verdict codes then strict bits in task order. Here 1 passed, 3 compiled and failed, 4 failed compilation. The Collider recomputes counts from these recorded vectors. Pair eligibility requires two retained members. It does not run the neural network.

Lean 4.36.0 checked 18 declarations. The exact per-declaration lists are in axioms.txt.

```text
sorry_count = 0
native_decide_count = 0
axioms = [propext, Classical.choice, Quot.sound]
negative_controls = 6
```

Negative controls refuted the wrong loop visit, packed stride, inverse, prefix boundary, value source and XOR generalization.

## Limits

This repeats the intervention from approved checkpoint C5, step 1825. Earlier pretraining, independent rediscovery of the design, fresh sealed testing and host timing equivalence are outside the claim. The published panels are spent. Do not train or select on them and then report them as held out. The B4 index XOR hypothesis failed. A single small gradient step is a limited comparator. The formal checks concern specified mathematical models. The execution checks concern actual generated code on finite inputs. Read LICENSES.md for rights and historical path conventions.
