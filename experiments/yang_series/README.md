# Nine papers on periodic SU(3) Wilson theory

Each record has its own manuscript, Lean proof file, axiom transcript, seeded Omega source, capsule, reproduction instructions and checksums. Choose one row for a self-contained reproduction. Papers 1 to 6 share a proof archive. Papers 7 through 9 include successive revisions of the proofs and use the same data archive. The linked instructions use the names in the downloaded record.

Papers 1 to 7 use version 1.0.1. Those revisions changed the typesetting while keeping the mathematical claims and proof inputs. Papers 8 and 9 use version 1.0.0. All nine follow the two-column Omega Principia format. The PDF comes first in the Zenodo file list and inside each replication ZIP, followed by the LaTeX source.

Across the nine Lean indices I found `sorry_count=0`, `native_decide_count=0` and `axioms=[propext, Classical.choice, Quot.sound]`. Each negative control refuted its proposed shortcut, including the attempt to replace the periodic prefactor by a single power. [Initial controls](controls.txt), [score controls](score-controls.txt), [support controls](support-controls.txt) and [volume controls](volume-controls.txt).

| Series | Paper and reproduction | Indexed claims | Zenodo |
|---|---|---:|---|
| 01 | [Uniform contraction of the periodic SU(3) Wilson transfer operator through β = 1.1502143](ym_transfer_contraction/REPRODUCE.md) | 37 | [10.5281/zenodo.25130566](https://doi.org/10.5281/zenodo.25130566) · [PDF](https://zenodo.org/records/25130566/files/00-ym_transfer_contraction.pdf) · [ZIP](https://zenodo.org/records/25130566/files/02-Yang-01-Replication.zip?download=1) |
| 02 | [A local Wilson loop and two-sided bounds on the SU(3) lattice mass](ym_local_loop/REPRODUCE.md) | 18 | [10.5281/zenodo.25130722](https://doi.org/10.5281/zenodo.25130722) · [PDF](https://zenodo.org/records/25130722/files/00-ym_local_loop.pdf) · [ZIP](https://zenodo.org/records/25130722/files/02-Yang-02-Replication.zip?download=1) |
| 03 | [Coercive plaquette covariance and two-step retention in periodic SU(3) gauge theory](ym_plaquette_covariance/REPRODUCE.md) | 18 | [10.5281/zenodo.25130723](https://doi.org/10.5281/zenodo.25130723) · [PDF](https://zenodo.org/records/25130723/files/00-ym_plaquette_covariance.pdf) · [ZIP](https://zenodo.org/records/25130723/files/02-Yang-03-Replication.zip?download=1) |
| 04 | [Testing a proposed spectral gap with sparse Euclidean differences and long ratios](ym_sparse_gap/REPRODUCE.md) | 18 | [10.5281/zenodo.25130785](https://doi.org/10.5281/zenodo.25130785) · [PDF](https://zenodo.org/records/25130785/files/00-ym_sparse_gap.pdf) · [ZIP](https://zenodo.org/records/25130785/files/02-Yang-04-Replication.zip?download=1) |
| 05 | [Vacuum subtraction and sharp lag factors for periodic Wilson correlators](ym_thermal_gram/REPRODUCE.md) | 24 | [10.5281/zenodo.25130977](https://doi.org/10.5281/zenodo.25130977) · [PDF](https://zenodo.org/records/25130977/files/00-ym_thermal_gram.pdf) · [ZIP](https://zenodo.org/records/25130977/files/02-Yang-05-Replication.zip?download=1) |
| 06 | [What 68 SU(3) chains determine about a common matrix of Wilson correlators](ym_three_archives/REPRODUCE.md) | 21 | [10.5281/zenodo.25131046](https://doi.org/10.5281/zenodo.25131046) · [PDF](https://zenodo.org/records/25131046/files/00-ym_three_archives.pdf) · [ZIP](https://zenodo.org/records/25131046/files/02-Yang-06-Replication.zip?download=1) |
| 07 | [Conditional score bounds for the periodic SU(3) Wilson transfer operator](ym_score/REPRODUCE.md) | 81 | [10.5281/zenodo.25131117](https://doi.org/10.5281/zenodo.25131117) · [PDF](https://zenodo.org/records/25131117/files/00-ym_score.pdf) · [ZIP](https://zenodo.org/records/25131117/files/02-Yang-07-Replication.zip?download=1) |
| 08 | [Four periodic SU(3) correlators and the limits of spectral inference](ym_support/REPRODUCE.md) | 84 | [10.5281/zenodo.25133663](https://doi.org/10.5281/zenodo.25133663) |
| 09 | [Volume growth of the thermal partition ratio in SU(3) lattice gauge theory](ym_volume/REPRODUCE.md) | 132 | [10.5281/zenodo.25136494](https://doi.org/10.5281/zenodo.25136494) |

I use the following distinctions in interpreting these papers.

* Papers 1 to 3 give estimates at fixed lattice spacing. The extension through $\beta=1.1502143$ is in `YangContraction.lean`. Its rate search is checked by the `FaceShift` declarations and replayed by `YangRates.lean` and `su3_shift_collider.om`.
* Paper 4 states which matching assumptions are needed to infer a spectral exclusion. It does not construct a continuum field theory.
* Paper 5 bounds finite period errors. The later lag argument in `YangThermalGram.lean` uses a trace bound. The 64-slice numerical comparison is an example.
* Paper 6 analyzes three existing archives separately. The matrix discrepancy is a deterministic compatibility test. The confidence level of a Monte Carlo estimate cannot be read off from it.
* Paper 7 controls a one-link conditional second moment and extends uniform contraction to $0<\beta<9923453/8625000$ at fixed spacing. The proof in `SU3ScorePhysical.lean` covers the full interval. The [table](score.txt) supplies convenient rounded upper bounds.
* Paper 8 compares the joint and separate spectral moment problems for the four measured differences. The constructed finite reversible chains allow every excited rate in the open unit interval. The Wilson estimate also requires independent control of the discrepancies and a centered observable bound. The resulting lower bound on the excited norm gives an upper bound on the lattice mass.
* Paper 9 proves a lower bound on the global thermal ratio at all positive couplings. It certifies when the bound crosses one bit on 408 dyadic paths. The implication for the true ratio applies on the high side of each crossing.

The nine proof indices have **433 entries**, corresponding to **432 distinct declarations**. `YangMills.Probe.nontrivial` is used twice. The shared file `YangSeriesControls.lean` contains three counterexamples for each of the first six papers plus two checks on the admission conditions. The separate file `YangScoreControls.lean` contains six counterexamples for paper 7 plus two admission checks. `YangSupportControls.lean` adds six counterexamples and four positive checks for paper 8. `YangVolumeControls.lean` checks two crossings, six counterexamples and two admission tests for paper 9. The shared controls are counted once in the series total. The additional shift and lag examples are outside this count.

## Recheck the repository files

From the root of Omega Principia, run

```sh
sh verify_node.sh --yang-series
```

The command compiles four evidence readers and all nine publication units with the local compiler, regenerates the capsules and compares each TeX file, citation file and metadata input. It rejects a one bit change and compares the coupling tables, the 171 support integers, the 408 volume rows and the generated Lean file. The script uses the packet and transcripts already in this directory. To rebuild the mathematical evidence, follow the instructions in the relevant row above. Those commands run the Lean kernel and compare the full transcript.

## Recreate the archives for papers 1 to 6

The repository stores the source revisions. Zenodo supplies the compressed files. The commands below use the original path selections and preserve the Git archive headers. Start at the root of Omega Principia with the Yang checkout at `../yang`. A Git version with different compression settings may produce a different byte sequence. In that case use the copies on Zenodo for the byte comparisons.

```sh
set -eu
mkdir -p build/ym
git -C ../yang archive --format=tar.gz --prefix=yang/ \
  c7eab4db76072e9ff559ef87966e21295ac7ce5f \
  LICENSE NOTICE lean-toolchain lakefile.toml lake-manifest.json proofs \
  src/su3_channel_collider.om src/su3_folded_collider.om \
  src/su3_ir_gap_wave10_irrep15.om src/su3_moving_window_collider.om \
  src/su3_orbit_collider.om src/su3_pair_collider.om \
  src/su3_partition_collider.om src/su3_six_collider.om \
  src/su3_temporal_collider.om src/su3_thermal_collider.om \
  src/su3_trace_collider.om src/su3_uv_floor_wave4_joint_closure.om \
  src/su3_window_archive.om \
  scripts/ReplayChannels.lean evidence/moving_window evidence/refinery \
  'evidence/wave10_canyon/w10ir_r*.txt' verify.sh > build/ym/ym-proofs.tar.gz
git archive --format=tar.gz --prefix=principia/ \
  8f653bb92593767fdbf7fb66ec0a5d64e605069d LICENSE NOTICE \
  'experiments/su3_4d_b600_L16_matched/raw_logs/b600_L16/chain_*.txt' \
  'experiments/su3_4d_b600_L16_path1_26k/raw_logs/chains/chain_*.txt' \
  'experiments/su3_4d_b600_L16_path1_26k/test2/raw_logs/chain_*.txt' \
  > build/ym/ym-data.tar.gz
(cd build/ym && shasum -a 256 ym-proof*.tar.gz ym-data.tar.gz)
```

The expected hashes are

```text
494659a27fae81b9d46c9a94bf179f18c43e78dc3ae4c30b112d64665d569d94  ym-proofs.tar.gz
a94730c4410a432ec5d020ea7cc4b6df59f791ea725f4dcc4141a047d8d62814  ym-data.tar.gz
```

Each of the first six `.packet` files contains the ordered axiom reports, the shared negative controls, the SU(2) and SU(3) collider transcripts, the Yang verification log and five input hashes. The `SHOW` mode checks the required fields and computes the full packet hash. The `CAPS` mode writes a 672 byte OMSC01 capsule. The per-paper publication units require the exact capsule for that paper. Check the separate SHA-256 file in the deposit before trusting any of the attached inputs.

## Recreate the proof archive for paper 7

The score packet adds the count, four selected rates and two sums. Its eleven input hashes cover the source and data archives, the Lean indices and transcripts, the Omega score program and the replay files. The commands below preserve the archive from the first six papers.

```sh
set -eu
mkdir -p build/score
git -C ../yang archive --format=tar.gz --prefix=yang/ \
  c17027d9b81765e67e59e514b3e719c5ae423250 \
  LICENSE NOTICE lean-toolchain lakefile.toml lake-manifest.json proofs \
  src/su3_channel_collider.om src/su3_folded_collider.om \
  src/su3_ir_gap_wave10_irrep15.om src/su3_moving_window_collider.om \
  src/su3_orbit_collider.om src/su3_pair_collider.om \
  src/su3_partition_collider.om src/su3_six_collider.om \
  src/su3_temporal_collider.om src/su3_thermal_collider.om \
  src/su3_trace_collider.om src/su3_uv_floor_wave4_joint_closure.om \
  src/su3_window_archive.om src/su3_shift_collider.om src/su3_score_collider.om \
  scripts/ReplayChannels.lean scripts/ReplayScore.lean evidence/moving_window evidence/refinery \
  'evidence/wave10_canyon/w10ir_r*.txt' verify.sh > build/score/ym-proofs.tar.gz
cp build/ym/ym-data.tar.gz build/score/ym-data.tar.gz
(cd build/score && shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz)
```

The new proof archive has SHA-256 `f40344ced8404b5367f016396eac89033e7022e727f44824858c9de8669c3bce`. The data hash stays the same. Use the [reproduction guide](ym_score/REPRODUCE.md) for the complete replay.

## Recreate the proof archive for paper 8

Start with the archive from paper 7. Retain the same paths and add the files introduced by the next Yang revision. The names in this selection contain no whitespace.

```sh
set -eu
mkdir -p build/support
tar -tzf build/score/ym-proofs.tar.gz | grep -v '/$' | sed 's,^yang/,,' > build/support/source-paths
git -C ../yang diff --name-only --diff-filter=A \
  c17027d9b81765e67e59e514b3e719c5ae423250 \
  15458f542ae5b95fe53b4d5f95e29dfdd11253b4 >> build/support/source-paths
LC_ALL=C sort -u build/support/source-paths > build/support/include
git -C ../yang archive --format=tar --prefix=yang/ \
  15458f542ae5b95fe53b4d5f95e29dfdd11253b4 $(cat build/support/include) | \
  gzip -n -9 > build/support/ym-proofs.tar.gz
cp build/ym/ym-data.tar.gz build/support/ym-data.tar.gz
(cd build/support && shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz)
```

The proof archive has SHA-256 `2566d1e5b9aac68f7d6bbc90cde3808af4e8d82b569ea37398f905eed40d1f1c`. The [replay instructions](ym_support/REPRODUCE.md) cover the 68 chain inputs, the independent arithmetic checks and the conditional partition bound.

## Recreate the proof archive for paper 9

Use the [volume replay guide](ym_volume/REPRODUCE.md) to rebuild all 44 modules and compare the certificate table to its Lean source. To prepare the source bundle from a sibling Yang checkout, start with the archive for paper 8.

```bash
set -euo pipefail
mkdir -p build/volume experiments/yang_series/ym_volume
cp -p build/support/ym-data.tar.gz build/volume/
cmp ../yang/proofs/SU3VolumeRows.lean experiments/yang_series/ym_volume/SU3VolumeRows.lean
tar -tzf build/support/ym-proofs.tar.gz|grep -v '/$'|sed 's,^yang/,,' > build/volume/source-paths
git -C ../yang diff --name-only --diff-filter=A 15458f54 c03e96c498d9acd92cfc845d9adcd01ada5d8c3b >>build/volume/source-paths
LC_ALL=C sort -u build/volume/source-paths >build/volume/include
git -C ../yang archive --format=tar --prefix=yang/ c03e96c498d9acd92cfc845d9adcd01ada5d8c3b $(cat build/volume/include) |gzip -n -9 >build/volume/ym-proofs.tar.gz
shasum -a 256 build/volume/ym-proofs.tar.gz
```

The expected digest is `761415a18b861d9c8c9a33dfadcde606c8486c2ee56d9a86885a21123f079529`. Only the full historical verifier needs the data archive.

## Provenance

The first 14 checkpoints are included in the following mapping. The common source archive for papers 1 to 6 ends at checkpoint 18. Checkpoint 19 supplies the added comparison proof included in the first paper. Papers 7, 8 and 9 use checkpoints 20, 21 and 22 respectively. The lag result in paper 5 is an additional proof in this repository.

| Checkpoint | Yang commit | Papers | Subject |
|---:|---|---|---|
| 1 | `bf09847b2bb394811e0e35132e71329e5dce0d26` | 1 | Prove SU(3) Wilson transfer contraction through beta one and test scaling limits |
| 2 | `49baeba13d838e24cf061a62c6004ff67a346981` | 1 | Extend the uniform SU(3) Wilson transfer bound through beta 1.07 |
| 3 | `9b9137b49054b47ffe389949435320454f649d1a` | 1 | Couple directional moments to prove the periodic Wilson bound through beta 1.10 |
| 4 | `7a9bb7d1c924652d40ed9c0ad3928bf6d0bb1387` | 1 | Split SU(3) center sectors and bound the periodic Wilson transfer through beta 1.13 |
| 5 | `81a32a3d156eee6852754d390681cea071724db8` | 4, 6 | Detect persistent subgap bands from sparse time differences and test mixed Wilson probes |
| 6 | `1d922e83cf266ab9908f1571c3039ad7290b145f` | 6 | Bracket common Wilson probe errors and exhibit matrix spectra with equal moments |
| 7 | `a6bc8bc7fb3d6d9735ca156830d259042ad0b84a` | 1 | Use one-sided SU(3) support to control periodic Wilson transfer through beta 1.14 |
| 8 | `601b4facdaa3a18fbf5791cee7a07dae006b2067` | 1 | Separate the adjoint and sextet energies through β = 1.15 |
| 9 | `c4e6a2e7f0767051960dcb1d646ccc663e4f361d` | 5, 6 | Separate both Wilson vacuum terms and test paired Principia contrasts |
| 10 | `cc4be792ab514ddad82afb475c47a9ef1b51451f` | 4 | Characterize gap tests by long Wilson ratios and bound microscopic retention |
| 11 | `c2dc9dc894bc8b9ee6cb99587f9125cb2ff95f71` | 2 | Bound the SU(3) lattice mass from both sides and constrain matched loop lengths |
| 12 | `93f506f7317ec6781711989b1fce3031480ecc3f` | 2 | Prove uniform four-link inversion and conditional reflection estimates |
| 13 | `797e166bc7be2e25c10bf5cbf950ef8c19ff7846` | 3 | Bound plaquette covariance at all couplings by paired link rotations |
| 14 | `0b98a412baac01cf145927171ca10f0d85d724b5` | 3 | Prove uniform two-step retention for spatial Wilson sums |
| 15 | `1dce856298a985b3519df962422f03aa828bfbf3` | 1, 3 | Exclude fixed spatial plaquette overlap under active ratio matching |
| 16 | `bf3e0b906284706bffbef8eb8f9217e13135b057` | 4 | Separate vacuum spectral weight from periodic transitions at late times |
| 17 | `04026096323ca1f368becbbbb09ec1a1a466a7b6` | 5 | Tighten the thermal remainder at late Wilson lags |
| 18 | `c7eab4db76072e9ff559ef87966e21295ac7ce5f` | 5, 6 | Use a doubly projected Gram kernel to tighten SU(3) thermal contrasts |
| 19 | `6658ccbb1aa1e8b96f48a94be4bef7abd5a07d43` | 1 | Compare conditional link laws to prove uniform SU(3) contraction through beta 1.1502143 |
| 20 | `c17027d9b81765e67e59e514b3e719c5ae423250` | 7 | Bound conditional SU(3) score fluctuations and extend uniform Wilson contraction |
| 21 | `15458f542ae5b95fe53b4d5f95e29dfdd11253b4` | 8 | Bound joint support, construct reversible chains at every excited rate and test Wilson partition excess |
| 22 | `c03e96c498d9acd92cfc845d9adcd01ada5d8c3b` | 9 | Bound the periodic thermal ratio in volume and certify 408 dyadic thresholds |

The papers describe the role of Codex in the mathematical work, formal proofs, programs and writing. Each manuscript carries CC BY 4.0. Source and data files retain the licenses and notices included with the records.
