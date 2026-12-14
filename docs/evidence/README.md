# Verifying the portfolio snapshots

Run `shasum -a 256 -c docs/evidence/SHA256SUMS.txt` from the root of the current checkout. This manifest follows the library generator, rendered catalog and research dashboard when their contents change.

[The earlier manifest](portfolio-b9242b70.sha256) preserves the eleven checksums from the Cortex supply release. It applies to revision `b9242b70356ddcf6898dcbf09d213142598bc592`. The historical release receipts retain their original observations.

To verify that snapshot without changing the current checkout, run these commands from a clone containing that revision.

```sh
snapshot=$(mktemp -d)
git archive b9242b70356ddcf6898dcbf09d213142598bc592 $(cut -c67- docs/evidence/portfolio-b9242b70.sha256) | tar -xf - -C "$snapshot"
cp docs/evidence/portfolio-b9242b70.sha256 "$snapshot/"
(cd "$snapshot" && shasum -a 256 -c portfolio-b9242b70.sha256)
```
