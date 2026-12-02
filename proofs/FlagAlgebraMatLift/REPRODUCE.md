# Reproducibility & Verification Guide — `flag_k7_matrix_lifting`

**Title:** Universal Finite-$n$ Matrix Flag-Algebra Lifting and Exact 128-Bit SDD-Cholesky $N=8$ Ramsey $K_5$ Certification: Standalone Lean 4.36.0 Soundness and Pure-Omega Verification  
**Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)  
**Source Repository:** https://github.com/drakestapleton/omega-principia (canonical mirror: https://interplane.io/drakestapleton/omega-principia, branch `main`)  

## 1. Fresh From-Scratch Standalone Lean 4.36.0 Build (11 Files, Zero Mathlib)

```sh
lean --version
for f in FlagAlgebraCore FlagAlgebraBridge FlagAlgebraLifting Graph8CompletenessCore \
         FlagAlgebraFastEval FlagAlgebraFastEval67 FlagAlgebraK5 FlagAlgebraPSD \
         FlagAlgebraPSDCheck FlagAlgebraMatLift FlagAlgebraMatNegCtrl; do
  LEAN_PATH=. lean -o "${f}.olean" "${f}.lean"
done
```

Expected: `0` errors, `0` warnings, `220` public + `31` private = `251` theorems, `6/6` broken-model negative controls (`neg_ctrl_1..6`), `0 sorry`, `0 native_decide`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.

## 2. Pure Seeded `OM-2` Capsule & 1-Bit Tamper Verification

```sh
{ printf 'target a64macos\n'; cat src/omsci_flag_k7_matrix_lifting.om; } | omc > /tmp/omsci_flag_k7_mat
chmod +x /tmp/omsci_flag_k7_mat && codesign -s - -f /tmp/omsci_flag_k7_mat
/tmp/omsci_flag_k7_mat < /dev/null
printf 'CAPS' | /tmp/omsci_flag_k7_mat > /tmp/rebuilt_flag.omp
cmp paper/flag_k7_matrix_lifting.omp /tmp/rebuilt_flag.omp && echo "CAPSULE_BIT_EXACT: PASS"
```
