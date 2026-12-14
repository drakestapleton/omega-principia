# Reproduce Wilson series 1 of 7

## Uniform contraction of the periodic SU(3) Wilson transfer operator through beta = 1.1502143

Open [00-ym_transfer_contraction.pdf](00-ym_transfer_contraction.pdf) to read the paper. In version 1.0.1 I restored the two-column Omega Principia format. The proof sources, numerical results and capsule are unchanged from [version 1.0.0](https://doi.org/10.5281/zenodo.25127814).

I prove a volume independent bound for the normalized four-dimensional SU(3) Wilson transfer operator on the orthogonal complement of its vacuum. For periodic sides L at least 3 the norm is at most 0.882433 throughout 0 &lt; beta &lt;= 1.15. I compare the two conditional laws by counting the faces incident on each updated link. This extends the norm estimate to 0.912695 through beta = 1.1501 and 0.999562 through beta = 1.1502143. The corresponding lower bounds on the mass in lattice units through 1.15 and 1.1502143 are 0.12507 and 0.000438. I give a finite-period covariance bound and prove that a binary search finds the least passing millionth at all 2,144 steps. The separate proposal through 1.182 still requires local angle bounds. The lattice spacing stays fixed.

The mathematical record is `YangContraction.lean` together with its imports in `ym-proofs.tar.gz`. The main transcript is `YangContraction.txt`. The capsule packages a list of 37 checked declarations and the replay evidence. I include both shared archives in every record so this paper can be checked on its own.

### Where to start in the proof

| Claim | Declaration |
| --- | --- |
| Uniform norm through 1.1502143 | `YangMills.FaceShift.through11502143` |
| Mass through 1.1502143 | `YangMills.FaceShift.mass` |
| Extended periodic covariance | `YangMills.FaceShift.covariance` |
| Comparison of conditional laws | `YangMills.FaceShift.change_beta` |
| Least passing millionth | `YangMills.FaceShift.optimal` |
| All 2,144 rates | `YangMills.FaceShift.staircase` |
| Stronger contraction through 1.15 | `YangMills.UnitRange.rate115` |
| Finite time covariance | `YangMills.Orbit.decay115` |
| Lattice mass with nonzero norm | `YangMills.UnitRange.mass_log115` |
| Nonzero norm at positive coupling | `YangMills.Probe.nontrivial` |
| Small coupling estimate | `YangMills.LinkRate.norm` |
| Unmarked recovery | `YangMills.TemporalProfile.norm_from_partitions` |
| Conditional extension | `SU3SlabGrid.Symmetric.conditional_ring` |

The transcript lists the full hypotheses, including the quantities held fixed and the order of quantifiers. The paper file imports the analytic estimates through 1.15, then proves the local comparison, the rational search and the extension through 1.1502143. The source archive is the common base. The change of coupling proof is in `YangContraction.lean` itself.

## 1. Verify the deposit

Extract `02-Yang-01-Replication.zip` into an empty directory. The first two entries are the PDF and [its LaTeX source](01-ym_transfer_contraction.tex). Alternatively, download the complete set of individual files from Zenodo, including the ZIP. Use the checksum list supplied with the set you chose. The list inside the ZIP covers its contents. The list on Zenodo also covers the ZIP itself. Run these commands there, using one Bash session. The commands need `shasum`, `cmp`, `tar`, a C locale, Git and the Lean toolchain manager elan. A first build needs network access for the compiler, Lean packages and any cache downloads. I used ARM64 Linux for the full Lean build. A fresh build of the complete project is substantial. The quick checks in sections 2 and 4 can be run separately.

```bash
set -euo pipefail
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tar -xzf ym-proofs.tar.gz
tar -xzf ym-data.tar.gz
paper=ym_transfer_contraction
unit=YangContraction
mkdir -p replay
sed -n '/^CHECKSUMS$/,/^END\/YANG01$/p' "$paper.packet" | sed '1d;$d' > replay/inputs.sha256
test "$(wc -l < replay/inputs.sha256)" -eq 5
shasum -a 256 -c replay/inputs.sha256
```

I froze the Yang project at `c7eab4db76072e9ff559ef87966e21295ac7ce5f`. The archive includes all 1,242 proof modules, the pinned manifest and 13 Omega programs used for the replay. The raw archive comes from Omega Principia at `8f653bb92593767fdbf7fb66ec0a5d64e605069d`. The three groups contain 16, 26 and 26 chains.

## 2. Replay the calculations

Use a matching ARM64 compiler. The following are two verified release options. The commands check the SHA-256 before extracting or running a binary. If you already have a verified compiler, you can instead set `OMC_BIN` to its absolute path.

```bash
case "$(uname -s)/$(uname -m)" in
  Linux/aarch64)
    pkg=omega-compiler-dbc6fed8c-linux-aarch64.tar.gz
    arc=2bbd8cc9afd74af907960f180706a850fd687e8cb9eca481e4a0a8b34e63e2e4
    bin=6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173 ;;
  Darwin/arm64)
    pkg=omega-compiler-dbc6fed8c-macos-arm64.tar.gz
    arc=b41f9e415336db6f4bf7fd3cc0ddb1d2e33a33ac86f932730d68c236b6ef70e6
    bin=abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c ;;
  *) echo 'These instructions use ARM64 Linux or Apple Silicon.' >&2; exit 2 ;;
esac
curl -fsSL "https://interplane.io/omega/downloads/$pkg" -o replay/compiler.tar.gz
echo "$arc  replay/compiler.tar.gz" | shasum -a 256 -c -
tar -xzf replay/compiler.tar.gz -C replay omc
echo "$bin  replay/omc" | shasum -a 256 -c -
export OMC_BIN="$PWD/replay/omc"
```

Run the source tree audit before populating `.lake`. It checks the supplied standalones, the Lean reconstruction of the tables, deliberately modified models, the archived interval results and the Omega calculations against raw chain files. It uses the archived sweep results. Regenerating that search is separate.

```bash
(cd yang && PRINCIPIA_ROOT=../principia sh verify.sh) > replay/verify.txt
cmp verify.txt replay/verify.txt
grep -Fx 'YANG_VERIFY_ALL=PASS' replay/verify.txt
```

The Omega programs closest to this paper are `yang/src/su3_orbit_collider.om`, `yang/src/su3_trace_collider.om`, `yang/src/su3_six_collider.om`. The finite replays check examples and controls. The inequalities for general fields or operators require the formal arguments.

## 3. Check the Lean proofs

The supplied `lean-toolchain` selects Lean 4.32.0. Use the existing `lake-manifest.json` without updating it. Mathlib is pinned at `81a5d257c8e410db227a6665ed08f64fea08e997`, and `ym_core` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The optional cache download can be omitted for a source build. The command below limits Lean parallelism.

```bash
export LEAN_NUM_THREADS=3
cp "$unit.lean" YangRates.lean yang/
(
  cd yang
  lake exe cache get
  lake build
  lake env lean -DwarningAsError=true -o "$unit.olean" "$unit.lean" > "../replay/$unit.txt"
  LEAN_PATH="$PWD" lake env lean -DwarningAsError=true --run YangRates.lean > ../replay/lean-rates.txt
  cmp ../shift.txt ../replay/lean-rates.txt
)
cmp "$unit.txt" "replay/$unit.txt"
grep "^'" "replay/$unit.txt" > replay/axioms.txt
test "$(wc -l < replay/axioms.txt)" -eq 37
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true YangSeriesControls.lean > replay/controls.txt
cmp controls.txt replay/controls.txt
```

The declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The counterexamples and two checks of the admission rule in `YangSeriesControls.lean` also work with Lean 4.32.0. In this paper the following negative controls passed.

- `YangSeries.neg_ctrl_11` rules out an increased four term mass threshold.
- `YangSeries.neg_ctrl_12` rules out a missing periodic prefactor.
- `YangSeries.neg_ctrl_13` rules out replacing a trace by one mode.

The table in `shift.txt` starts with 2144. The next 2144 lines give the least admissible millionths from step zero through 2143. Each step increases the upper coupling by one ten-millionth. The last two lines are the sum and the sum weighted by the one-based position. The Lean proof of optimality concerns this scalar test. It places no lower bound on the physical operator norm.

## 4. Rebuild the capsule and the manuscript

The first two programs run a small SU(2) lattice diagnostic and separate SU(3) finite checks. I include them for comparison. The header in `colliders.txt` records the machine that made the original log. Compare the payload after that header.

```bash
for src in su3_shift_collider omsci_open_collider omsci_yang_mills_su3 omsci_yang_series "omsci_${paper}_publish"; do
  if [ "$(uname -s)" = Darwin ]; then
    { printf 'target a64macos\n'; cat "$src.om"; } | "$OMC_BIN" > "replay/$src"
    chmod +x "replay/$src"
    codesign -s - -f "replay/$src"
  else
    "$OMC_BIN" < "$src.om" > "replay/$src"
    chmod +x "replay/$src"
  fi
done
{
  head -1 colliders.txt
  printf 'SHARD 1 0 1\n' | replay/omsci_open_collider
  replay/omsci_yang_mills_su3 < /dev/null
} > replay/colliders.txt
cmp colliders.txt replay/colliders.txt
replay/su3_shift_collider </dev/null > replay/omega-rates.txt
cmp shift.txt replay/omega-rates.txt
for pair in L:62 X:63 XX:61 q:61; do
  rc=0
  printf '%s' "${pair%:*}" | replay/su3_shift_collider > replay/bad-rate || rc=$?
  test "$rc" -eq "${pair#*:}"
  test ! -s replay/bad-rate
done
reader=replay/omsci_yang_series
emit="replay/omsci_${paper}_publish"
echo "26fcb193f6a94a6a164b39aa153587d11fe082a74ba542cd1d1deccf88e88020  $paper.packet" | shasum -a 256 -c -
{ printf SHOW; cat "$paper.packet"; } | "$reader" > replay/show.txt
cmp "$paper.witness.txt" replay/show.txt
{ printf CAPS; cat "$paper.packet"; } | "$reader" > replay/regenerated.omp
cmp "$paper.omp" replay/regenerated.omp
{ printf VERI; cat replay/regenerated.omp; } | "$reader"
for spec in TEX1:tex ZEN1:zenodo.json CFF1:cff; do
  ext=${spec#*:}
  { printf '%s' "${spec%:*}"; cat replay/regenerated.omp; } | "$emit" > "replay/$paper.$ext"
  original="$paper.$ext"
  if [ "$ext" = tex ]; then original="01-$paper.tex"; fi
  cmp "$original" "replay/$paper.$ext"
done
```

To replay the negative test, flip the low bit of the leading letter O. The publisher must return 61 with an empty output.

```bash
rc=0
{ printf 'TEX1N'; tail -c +2 "$paper.omp"; } | "$emit" > replay/rejected.tex || rc=$?
test "$rc" -eq 61
test ! -s replay/rejected.tex
```

I used Tectonic 0.17.0 to build the PDF twice in separate clean directories. To repeat the build and compare it with the first file in the deposit, run the following commands with the same TeX bundle.

```bash
SOURCE_DATE_EPOCH=1797076800 tectonic --outdir replay "replay/$paper.tex"
cmp "00-$paper.pdf" "replay/$paper.pdf"
```

The checks above compare the generated TeX exactly. Font, TeX package and PDF metadata versions can change the resulting PDF bytes. The JSON comparison concerns the input to the upload client. The client adds repository links and Zenodo assigns the identifiers.

## 5. Reconstruct the packet from the individual results

After sections 1 through 4, reproduce the ordering of the SHA-256 lines and compare every byte.

```bash
{
  printf 'YANG01/1\n'
  cat replay/axioms.txt
  printf 'CONTROLS\n'
  cat replay/controls.txt
  printf 'COLLIDERS\n'
  cat replay/colliders.txt replay/verify.txt
  printf 'CHECKSUMS\n'
  shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz YangSeriesControls.lean "$unit.lean" "$unit.txt"
  printf 'END/YANG01\n'
} > replay/regenerated.packet
cmp "$paper.packet" replay/regenerated.packet
```

The expected OMSC01 header values are `0xaad4e92a03eb6023` for the accumulator and `0x8b89c41fd33e1bed` for the root. The full scan and rejection evidence is in `omega_inspector_ym_transfer_contraction_checks.md`. The SHA-256 manifest covers every supplied file other than itself.

### Provenance

These are the contributing Yang commits in chronological order.

- `bf09847b2bb394811e0e35132e71329e5dce0d26` Prove SU(3) Wilson transfer contraction through beta one and test scaling limits.
- `49baeba13d838e24cf061a62c6004ff67a346981` Extend the uniform SU(3) Wilson transfer bound through beta 1.07.
- `9b9137b49054b47ffe389949435320454f649d1a` Couple directional moments to prove the periodic Wilson bound through beta 1.10.
- `7a9bb7d1c924652d40ed9c0ad3928bf6d0bb1387` Split SU(3) center sectors and bound the periodic Wilson transfer through beta 1.13.
- `a6bc8bc7fb3d6d9735ca156830d259042ad0b84a` Use one-sided SU(3) support to control periodic Wilson transfer through beta 1.14.
- `601b4facdaa3a18fbf5791cee7a07dae006b2067` Separate the adjoint and sextet energies through β = 1.15.
- `1dce856298a985b3519df962422f03aa828bfbf3` Exclude fixed spatial plaquette overlap under active ratio matching.

The manuscript and figures carry CC BY 4.0. Software and proof files retain their stated licenses. The two archives include their license and notice files.
