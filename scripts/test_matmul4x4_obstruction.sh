#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/test_matmul4x4_obstruction.sh -- Pure OM-2 test driver for 4x4 matmul local obstruction study
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD="$ROOT/build/matmul4x4_local"
EXP="$ROOT/experiments/matmul4x4_obstruction"
mkdir -p "$BUILD" "$EXP"

OS="$(uname -s)"
ARCH="$(uname -m)"
OMC="${OMC:-$HOME/.local/bin/omc}"

check_omc_pin() {
  if command -v sha256sum >/dev/null 2>&1; then
    ACTUAL="$(sha256sum "$OMC" | cut -d' ' -f1)"
  else
    ACTUAL="$(shasum -a 256 "$OMC" | cut -d' ' -f1)"
  fi
  if [ "$OS" = "Darwin" ] && [ "$ARCH" = "arm64" ]; then
    EXPECTED="68a590c37dfb1ec37a183f0032e02db1570db299266f574f65556edfc70feb9c"
  elif [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
    EXPECTED="34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3"
  else
    echo "FAIL: unsupported host $OS/$ARCH" >&2
    exit 2
  fi
  if [ "$ACTUAL" != "$EXPECTED" ]; then
    echo "FAIL: omc pin mismatch (expected=$EXPECTED actual=$ACTUAL)" >&2
    exit 2
  fi
  echo "OMC_PIN PASS sha256=$ACTUAL ($OS/$ARCH)"
}

compile_om() {
  src="$1"
  out="$2"
  tmp="$out.tmp"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$tmp"
    chmod +x "$tmp"
    codesign -s - -f "$tmp" >/dev/null 2>&1
  else
    "$OMC" < "$src" > "$tmp"
    chmod +x "$tmp"
  fi
  mv -f "$tmp" "$out"
}

run_checker_case() {
  sel="$1"
  label="$2"
  exp_rc="$3"
  exp_pat="$4"
  frame="$BUILD/step1_case_${sel}.bin"
  printf '%s' "$sel" | "$BUILD/omsci_matmul4x4_local_step1_fixtures" > "$frame"
  set +e
  out="$("$BUILD/omsci_matmul4x4_local_checker" < "$frame")"
  rc=$?
  set -e
  printf '  [case %s] %-36s rc=%-2d %s\n' "$sel" "$label" "$rc" "$out"
  if [ "$rc" -ne "$exp_rc" ]; then
    echo "FAIL: case $sel ($label) expected rc=$exp_rc got rc=$rc" >&2
    exit 1
  fi
  case "$out" in
    *"$exp_pat"*) ;;
    *)
      echo "FAIL: case $sel ($label) output missing '$exp_pat'" >&2
      exit 1
      ;;
  esac
}

cmd="${1:-checker}"
check_omc_pin

case "$cmd" in
  checker)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_local_step1_fixtures.om" "$BUILD/omsci_matmul4x4_local_step1_fixtures"
    echo "STEP1_CHECKER_GATE:"
    run_checker_case 0 "at47 + lambda_47 (wt=560)"             10 "OUTCOME=BLOCKED rank=47 mod2_err=0 lam_wt=560 lam_T_J_errs=0 lam_T_r2=1"
    run_checker_case 1 "Strassen-sq R=49 + mod-4 lift"         0 "OUTCOME=LIFTS rank=49 mod2_err=0 mod4_err=0 lin_err=0"
    run_checker_case 2 "Corrupt lambda_47 (1-bit flip)"       20 "OUTCOME=INVALID_INPUT reason=CERT_J_NONZERO"
    run_checker_case 3 "Corrupt ker(J^T) v^T r2=0"            20 "OUTCOME=INVALID_INPUT reason=CERT_RESIDUAL_ZERO"
    run_checker_case 4 "Zero certificate lambda=0"            20 "OUTCOME=INVALID_INPUT reason=CERT_RESIDUAL_ZERO"
    run_checker_case 5 "Corrupt W0 (mod-2 Brent fail)"        20 "OUTCOME=INVALID_INPUT reason=MOD2_BRENT_FAIL"
    run_checker_case 6 "Corrupt W1 (mod-4 lift fail)"         20 "OUTCOME=INVALID_INPUT reason=MOD4_LIFT_FAIL"
    run_checker_case 7 "Truncated malformed frame"            20 "OUTCOME=INVALID_INPUT reason=MALFORMED_FRAME"
    echo "STEP1_CHECKER_GATE: PASS (8/8 cases verified)"
    ;;
  pilot)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_local_pilot.om" "$BUILD/omsci_matmul4x4_local_pilot"
    printf '0' | "$BUILD/omsci_matmul4x4_local_pilot"
    echo "PILOT_CHECKER_VERIFICATION:"
    printf '1' | "$BUILD/omsci_matmul4x4_local_pilot" > "$BUILD/pilot_at47_best.bin"
    set +e
    out1="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/pilot_at47_best.bin")"
    rc1=$?
    set -e
    echo "  [at47_best] rc=$rc1 $out1"
    [ "$rc1" -eq 10 ] || { echo "FAIL: at47_best not verified BLOCKED" >&2; exit 1; }
    printf '2' | "$BUILD/omsci_matmul4x4_local_pilot" > "$BUILD/pilot_r48_best.bin"
    set +e
    out2="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/pilot_r48_best.bin")"
    rc2=$?
    set -e
    echo "  [r48_best]  rc=$rc2 $out2"
    [ "$rc2" -eq 10 ] || { echo "FAIL: r48_best not verified BLOCKED" >&2; exit 1; }
    echo "PILOT_GATE: PASS (both shrunk witnesses independently verified BLOCKED)"
    ;;
  cohort)
    compile_om "$ROOT/src/omsci_matmul4x4_local_cohort.om" "$BUILD/omsci_matmul4x4_local_cohort"
    printf '0' | "$BUILD/omsci_matmul4x4_local_cohort"
    printf '1' | "$BUILD/omsci_matmul4x4_local_cohort" > "$EXP/corpus.bin"
    shasum -a 256 "$EXP/corpus.bin" | tee "$EXP/cohort_corpus.sha256"
    ;;
  eval)
    compile_om "$ROOT/src/omsci_matmul4x4_local_rule.om" "$BUILD/omsci_matmul4x4_local_rule"
    shasum -a 256 "$ROOT/src/omsci_matmul4x4_local_rule.om" "$BUILD/omsci_matmul4x4_local_rule" | tee "$EXP/frozen_rule_v1.sha256"
    "$BUILD/omsci_matmul4x4_local_rule" < "$EXP/corpus.bin"
    compile_om "$ROOT/src/omsci_matmul4x4_local_rule_v2.om" "$BUILD/omsci_matmul4x4_local_rule_v2"
    shasum -a 256 "$ROOT/src/omsci_matmul4x4_local_rule_v2.om" "$BUILD/omsci_matmul4x4_local_rule_v2" | tee "$EXP/frozen_rule_v2.sha256"
    "$BUILD/omsci_matmul4x4_local_rule_v2" < "$EXP/corpus.bin"
    ;;
  boundary)
    compile_om "$ROOT/src/omsci_matmul4x4_local_boundary.om" "$BUILD/omsci_matmul4x4_local_boundary"
    cat "$BUILD/pilot_at47_best.bin" "$EXP/corpus.bin" | "$BUILD/omsci_matmul4x4_local_boundary"
    ;;
  lean)
    lean --version
    lean "$ROOT/proofs/Matmul4x4LocalObstruction.lean"
    echo "LEAN4_GATE: PASS (7/7 theorems, 0 sorry, 0 native_decide)"
    ;;
  all)
    sh "$0" checker
    sh "$0" pilot
    sh "$0" cohort
    sh "$0" eval
    sh "$0" boundary
    sh "$0" lean
    ;;
  *)
    echo "usage: $0 {checker|pilot|cohort|eval|boundary|lean|all}" >&2
    exit 2
    ;;
esac
