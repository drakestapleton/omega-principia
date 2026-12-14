# Sign constraints for partial updates of a plaquette

M. Drake Stapleton, AIEN (Omega Principia), Paper 606, version 1.0.0, 14 December 2026. Discovery DISC-20261214-003.

## What I tested

The sign masks 3 and 12 close. They disagree outside each nonempty proper block in at least one surviving coordinate. A full replacement leaves no survivor. With four equal angles the same first sign can belong to distinct closing masks. The upper and lower estimates for the heat bath still require their stated analytic inputs.

Start with BLOCKS.md for the mask argument and THEOREM.md for the two local tests. PHASE.md, SHIFT.md, ASYMPTOTIC.md, SHADOWS.md and VOLUME.md document the parameter restrictions, unsuccessful generalizations and volume dependence. In the fixed mixture limit the weights are independent of beta, the localizing mass must be positive and the exponential estimate must hold eventually. The real implication can be checked independently of the derivation of that estimate. A bound on the local conditional form is insufficient to identify a physical mass.

No part of this release establishes a continuum mass gap. The software checks explicit finite identities and implications under hypotheses. The prose specifies where the applications also require analytic arguments. See the article's AI Tooling Disclosure for the contributions of OpenAI Codex (GPT-6).

## Start with the capsule

Download `02-PlaquetteUpdates-Replication.zip`. The first two entries are the reviewed PDF and its source. Zenodo also supplies them separately. Use an empty directory. The outer SHA256SUMS.txt covers the deposit when all files have been downloaded. The inner FILES.sha256 covers the contents of this archive except itself.

```sh
unzip 02-PlaquetteUpdates-Replication.zip -d article
cd article
sha256sum -c FILES.sha256
sh verify_node.sh --ym-link
```

On macOS use `shasum -a 256 -c FILES.sha256`. Set OMC to an absolute path to select an installed compiler. The verifier prints the compiler and executable SHA-256 values. I tested native Apple Silicon, Linux ARM64 on Spark and Raspberry Pi 5, and a separate Linux x86_64 target under QEMU 8.2.2 on ARM64. See `replication/ym_link_obstruction/machines/` for the distinction.

Expect `YANG_PLAQUETTE_PASS` and capsule SHA-256 `62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b`. The verifier checks the input manifest, recreates the exact calculation, stage trace and 672 bytes, requires the FULL and FLAT counterexamples to exit 76, and tests malformed commands, wrong lengths and a one-bit change. The translator regenerates the LaTeX, metadata input and citation file from the capsule. A damaged input must produce no article. The paper PDF has SHA-256 `bd2e121674edd3c67a1c462c6afe1824912282c47f692cadab5d8ded79df9534`. To retypeset with Tectonic 0.17.0 and the same bundle, use the original job name and creation time.

```sh
cp 01-ym_link_obstruction.tex paper/ym_link_obstruction.tex
SOURCE_DATE_EPOCH=1797244870 tectonic paper/ym_link_obstruction.tex
cmp paper/ym_link_obstruction.pdf 00-ym_link_obstruction.pdf
```

## Replay the native proof objects

The directory below is separate from the article. Run from the archive root in Bash on Linux ARM64. Use GNU coreutils and Make. From [Omega](https://interplane.io/drakestapleton/omega-mv) take `seed/out/omc` from revision `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8` for OMC and from `2480074f284aee7eca41643579ee37df6f1c0664` for CHECKER_OMC. Set both variables to absolute executable paths. The checker sources from Evidentia revision `61ed15d6327b2b7d549f6ea6c8b55175175ea467` are included. The older compiler can build the calculations but rejects a seven argument definition in the proof store.

```sh
set -eu
printf '%s  %s\n' 34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3 "$OMC" | sha256sum -c -
printf '%s  %s\n' 6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173 "$CHECKER_OMC" | sha256sum -c -
article=$PWD
study=$(mktemp -d)
unzip -q replication/ym_studies/Methods.zip -d "$study"
unzip -q replication/ym_link_obstruction/native/Plaquette-Certificates.zip -d "$study"
cd "$study"
sha256sum -c METHODS.sha256
make -C checker check-native OMC="$CHECKER_OMC"
export EV="$PWD/checker/build"
mkdir -p bin
"$OMC" <src/wideliteral.om >bin/wideliteral
chmod +x bin/wideliteral
bash replay/all-v6-command.txt $(cat "$article/replication/ym_link_obstruction/native/BUNDLES")
cd "$article"
```

For a shorter check replace the argument list with `window`. Expect one `verified` line per requested name. A misspelled name must exit 63. Each replay regenerates the proof input and encoded terms, compares bytes, verifies the expected root with zero declared axioms, then compares the goal list. The goal counts include intermediate steps. They overlap between studies. See README.md inside Methods.zip for the complete study index, GRAPH.md for the two citation snapshots and CORTEX.md for the offline lookup tests. A citation alone supplies no proof.

## Check the independent formal statements

Open `proofs/PlaquetteUpdates.lean` for the 21 named core theorems including four refutations. Run the following in the archive root with the specified toolchains installed through elan. The deliberate failures should give three false propositions. A missing import is a setup error.

```sh
unset LEAN_PATH
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true proofs/PlaquetteUpdates.lean
scratch=$(mktemp -d)
cp replication/ym_link_obstruction/controls/Rejected.lean.in "$scratch/Rejected.lean"
if lean +leanprover/lean4:v4.36.0 "$scratch/Rejected.lean" >"$scratch/rejected.log" 2>&1
then
  echo 'unexpected acceptance'
  exit 1
fi
test "$(grep -c 'is false' "$scratch/rejected.log")" = 3
```

The companion has 5 named real statements. I used Lean 4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` from the Yang dependency manifest. Point MATHLIB at a Lake project with this revision and its dependencies built, or a built standalone checkout. The tested project pinned this revision in lake-manifest.json with SHA-256 `2b1dd3b0d7d2c3dc8a8a310075346891b45d2fe773088e6202bbaf21b9401624`. Use the preceding scratch directory or create a new one.

```sh
article=$PWD
libs=$(cd "$MATHLIB" && lake env printenv LEAN_PATH)
(
export LEAN_PATH="$scratch:$libs"
lean +leanprover/lean4:v4.32.0 -DwarningAsError=true -R proofs -o "$scratch/PlaquetteUpdates.olean" proofs/PlaquetteUpdates.lean
lean +leanprover/lean4:v4.32.0 -DwarningAsError=true replication/ym_link_obstruction/formal/PlaquetteUpdatesReal.lean
)
```

Compare the exact printed dependencies in `replication/ym_link_obstruction/formal/`. The union is propext, Classical.choice and Quot.sound. See `receipts/omega_inspector_ym_link_obstruction_checks.md` for the inspections, controls and collider transcript. The independent checks establish the encoded propositions. They do not certify every step of the article or the compiler.

The article, figures and notes carry CC BY 4.0. Software and formal sources retain their stated licenses. See LICENSE, NOTICE and the notices inside the methods archive.
