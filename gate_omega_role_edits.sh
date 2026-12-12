#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
set -eu
cd "$(dirname "$0")"
e=experiments/omega_role_edits
p=paper/omega_role_edits
tmp=$(mktemp -d "${TMPDIR:-/tmp}/gate-omega-roles.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
if command -v sha256sum >/dev/null; then sha256sum -c "$e/SHA256SUMS.txt" >/dev/null
else shasum -a 256 -c "$e/SHA256SUMS.txt" >/dev/null; fi
omc=${OMC:-omc}
build() {
  case "$(uname -sm)" in
    'Linux aarch64') "$omc" <"$1" >"$2" ;;
    'Linux x86_64') { printf 'target x86linux\n'; cat "$1"; }|"$omc" >"$2" ;;
    'Darwin arm64') { printf 'target a64macos\n'; cat "$1"; }|"$omc" >"$2"
      codesign -s - -f "$2" ;;
    *) exit 2 ;;
  esac
  chmod +x "$2"
}
build src/omsci_omega_role_edits.om "$tmp/check"
build src/omsci_omega_role_edits_publish.om "$tmp/emit"
{ printf SEAL; cat "$e/scores.txt"; } | "$tmp/check" >"$tmp/out"
cmp "$tmp/out" "$p.omp"
{ printf VERI; cat "$p.omp"; } | "$tmp/check" >"$tmp/result"
grep -qx VERIFY_OK "$tmp/result"
printf SHOW | "$tmp/check" >"$tmp/stats"
cmp "$tmp/stats" "$e/outcomes.txt"
printf TEST | "$tmp/check" >"$tmp/test"
grep -qx 'Mutants rejected 5376/5376' "$tmp/test"
grep -Fxq '\documentclass[10pt,twocolumn]{article}' "$p.tex"
grep -Fxq '\maketitle' "$p.tex"
grep -Fxq '\begin{abstract}' "$p.tex"
grep -Fxq '\begin{table*}[t]' "$p.tex"
for mode in 'TEX1 tex' 'ZEN1 zenodo.json' 'CFF1 cff'; do
  set -- $mode
  { printf %s "$1"; cat "$p.omp"; } | "$tmp/emit" >"$tmp/printed"
  cmp "$tmp/printed" "$p.$2"
done
reject() {
  if "$1" >"$tmp/bad"; then exit 1; else test "$?" = 61; fi
  test ! -s "$tmp/bad"
}
{ printf SEAL; sed '1s/^4/1/' "$e/scores.txt"; } | reject "$tmp/check"
{ printf VERI; head -c 671 "$p.omp"; } | reject "$tmp/check"
{ printf VERI; cat "$p.omp"; printf x; } | reject "$tmp/check"
{ printf TEX1; printf N; tail -c 671 "$p.omp"; } | reject "$tmp/emit"
{ printf ZEN1; cat "$p.omp"; printf x; } | reject "$tmp/emit"
{ printf CFF1; head -c 671 "$p.omp"; } | reject "$tmp/emit"
"${LEAN:-lean}" -DwarningAsError=true proofs/OmegaRoleEdits.lean >"$tmp/axioms"
cmp "$tmp/axioms" "$e/axioms.txt"
test "$(wc -l <"$tmp/axioms")" -eq 18
test "$(grep -c 'Checks.neg_ctrl_' "$tmp/axioms")" -eq 6
if grep -Eq 'sorryAx|ofReduceBool|native_decide|sorry' proofs/OmegaRoleEdits.lean "$tmp/axioms"; then exit 1; fi
echo 'PASS Omega role edits, 504 archived outcomes, 5376 mutants, 18 Lean declarations'
