# Public evidence for Paper 601

[Zenodo record 25172647](https://zenodo.org/records/25172647) is version 1.0.0 of [concept 25172646](https://doi.org/10.5281/zenodo.25172646). The [publication receipt](../../../paper/omega_immortal_wave1_kernel_omia.publication.json) records the DOI. The [nine discovery checks](../discovery/fulfill_result.tsv) ended in a dry run before the live submission.

## Release and readback

* The [layout test](layout.log) used the two-column checker compiled with the Spark harness pin. Its assembled source matches Omega Harness commit `65a51afd40ec3f476515d3bbbb255facec9bb6d5` exactly. The source matched the header of Paper 591. Copies with one column and with a different margin both failed with code 79. The article has four pages. Its [typesetting log](../discovery/paper/omega_immortal_wave1_kernel_omia.log.gz) has no overfull boxes.
* The [publisher tests](self-test.log), [bundle rehearsal](publish-dry.log) and [last local replay](last-replay.log) preceded [publication](publish.log). The publisher found no matching title in the depositing account.
* The [public checks](verification.log) cover DOI resolution, the PDF preview and 19 downloads. I compared the 18 payloads with the release inputs and checked them with the downloaded [SHA-256 manifest](SHA256SUMS.txt). These paths refer to files saved together under their Zenodo filenames.
* The [archive listing](order.list) begins with the reviewed PDF and its source. The [downloaded replay](download-replay.log) checked all 62 entries in `FILES.sha256` before running the witness and the translator controls. The [guide](../REPRODUCE.md) describes the independent proof checks.

## What the checks establish

The theorem concerns a formal calculus. The finite registries and program tables test the implementation against small cases. The [main Lean source](../../../proofs/ReflectionSupport.lean) supplies the general proof. It includes 58 public theorems, eight of them controls, and one private lemma. The eight integer implications checked by the native certificate are a separate, smaller set of claims.

The [4.33.1 export](../omev2-433.log) passed the native kernel with the three declared Lean axioms. A policy permitting no axioms rejected that export with code 73. The separate [Zinga capsule replay](verification.log) tests artifact identity and format. It does not change the axiom policy. The original Immortal Wave 1 experiments remain background evidence. Their complete correctness does not follow from these results.
