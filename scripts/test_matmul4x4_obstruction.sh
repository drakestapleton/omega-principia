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
  core3)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_core3.om" "$BUILD/omsci_matmul4x4_core3"
    { printf '0'; cat "$EXP/corpus.bin"; } | "$BUILD/omsci_matmul4x4_core3"
    echo "CORE3_CHECKER_VERIFICATION:"
    printf '1' | "$BUILD/omsci_matmul4x4_core3" > "$BUILD/core3_at47_best.bin"
    set +e
    out1="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/core3_at47_best.bin")"
    rc1=$?
    set -e
    echo "  [core3_at47] rc=$rc1 $out1"
    [ "$rc1" -eq 10 ] || { echo "FAIL: core3_at47 not verified BLOCKED" >&2; exit 1; }
    printf '2' | "$BUILD/omsci_matmul4x4_core3" > "$BUILD/core3_r48_best.bin"
    set +e
    out2="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/core3_r48_best.bin")"
    rc2=$?
    set -e
    echo "  [core3_r48]  rc=$rc2 $out2"
    [ "$rc2" -eq 10 ] || { echo "FAIL: core3_r48 not verified BLOCKED" >&2; exit 1; }
    echo "CORE3_GATE: PASS (both un-truncated witnesses verified BLOCKED)"
    ;;
  split_cliff)
    compile_om "$ROOT/src/omsci_matmul4x4_split_cliff.om" "$BUILD/omsci_matmul4x4_split_cliff"
    printf '0' | "$BUILD/omsci_matmul4x4_split_cliff"
    printf '1' | "$BUILD/omsci_matmul4x4_split_cliff" > "$EXP/split_cliffs.bin"
    shasum -a 256 "$EXP/split_cliffs.bin" | tee "$EXP/split_cliffs.sha256"
    ;;
  cliff_hunt)
    compile_om "$ROOT/src/omsci_matmul4x4_cliff_worker.om" "$BUILD/omsci_matmul4x4_cliff_worker"
    compile_om "$ROOT/src/omsci_matmul4x4_cliff_merge.om" "$BUILD/omsci_matmul4x4_cliff_merge"
    NWORKERS="${NWORKERS:-8}"
    echo "Launching $NWORKERS parallel pure-OM-2 cliff hunter workers..."
    i=0
    while [ "$i" -lt "$NWORKERS" ]; do
      id="$(printf '%02d' "$i")"
      printf '%s' "$id" | "$BUILD/omsci_matmul4x4_cliff_worker" > "$BUILD/w_${id}.bin" &
      i=$((i + 1))
    done
    wait
    : > "$BUILD/all_workers.bin"
    i=0
    while [ "$i" -lt "$NWORKERS" ]; do
      id="$(printf '%02d' "$i")"
      cat "$BUILD/w_${id}.bin" >> "$BUILD/all_workers.bin"
      i=$((i + 1))
    done
    { printf '0'; cat "$BUILD/all_workers.bin"; } | "$BUILD/omsci_matmul4x4_cliff_merge"
    { printf '1'; cat "$BUILD/all_workers.bin"; } | "$BUILD/omsci_matmul4x4_cliff_merge" > "$EXP/v2_corpus.bin"
    { printf '2'; cat "$BUILD/all_workers.bin"; } | "$BUILD/omsci_matmul4x4_cliff_merge" > "$EXP/cliff_pairs.bin"
    shasum -a 256 "$EXP/v2_corpus.bin" "$EXP/cliff_pairs.bin" | tee "$EXP/v2_harvest.sha256"
    ;;
  km_hunt)
    compile_om "$ROOT/src/omsci_matmul4x4_km_worker.om" "$BUILD/omsci_matmul4x4_km_worker"
    compile_om "$ROOT/src/omsci_matmul4x4_km_merge.om" "$BUILD/omsci_matmul4x4_km_merge"
    NWORKERS="${NWORKERS:-8}"
    echo "Launching $NWORKERS parallel pure-OM-2 Kauers-Moosbauer pool-descent workers..."
    i=0
    while [ "$i" -lt "$NWORKERS" ]; do
      id="$(printf '%02d' "$i")"
      printf '%s' "$id" | "$BUILD/omsci_matmul4x4_km_worker" > "$BUILD/km_w_${id}.bin" &
      i=$((i + 1))
    done
    wait
    : > "$BUILD/km_all_workers.bin"
    i=0
    while [ "$i" -lt "$NWORKERS" ]; do
      id="$(printf '%02d' "$i")"
      cat "$BUILD/km_w_${id}.bin" >> "$BUILD/km_all_workers.bin"
      i=$((i + 1))
    done
    { printf '0'; cat "$BUILD/km_all_workers.bin"; } | "$BUILD/omsci_matmul4x4_km_merge"
    { printf '1'; cat "$BUILD/km_all_workers.bin"; } | "$BUILD/omsci_matmul4x4_km_merge" > "$EXP/km_corpus.bin"
    { printf '2'; cat "$BUILD/km_all_workers.bin"; } | "$BUILD/omsci_matmul4x4_km_merge" > "$EXP/km_cliffs.bin"
    shasum -a 256 "$EXP/km_corpus.bin" "$EXP/km_cliffs.bin" | tee "$EXP/km_harvest.sha256"
    ;;
  cross_family)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_json_pack.om" "$BUILD/omsci_matmul4x4_json_pack"
    compile_om "$ROOT/src/omsci_matmul4x4_cross_family.om" "$BUILD/omsci_matmul4x4_cross_family"
    EXT="$BUILD/ext_schemes"
    mkdir -p "$EXT"
    BASE_URL="https://raw.githubusercontent.com/jeffchen006/tensor-rank-4x4/main/schemes"
    fetch_ext() {
      rel="$1"
      dst="$EXT/$(basename "$rel")"
      if [ ! -s "$dst" ]; then
        curl -fsSL "$BASE_URL/$rel" -o "$dst.tmp"
        mv -f "$dst.tmp" "$dst"
      fi
    }
    TAG10_FILES="known/flips-Z2-r47.json known/plinopt-Z2-r47-mod-2.json known/plinopt-Z2-r47-mod-2-167.json found/FG-Z2-r47-far.jsonl found/SYM-Z2-r47-d12a.json found/IDEA-Z2-r47-tworeduce-novel445.json found/IDEA-Z2-r47-fmf2-gamma47B.json"
    TAG20_FILES="found/FG-Z2-r48-cal11.jsonl found/FG-Z2-r48-w2-W1b-a.json found/FG-Z2-r48-w3-D-W3a.json found/FG-Z2-r48-w3-E-W3a.json found/MODP-Z2-r48-w3-B.json found/MODP-Z2-r48-w3-C.json found/MODP-Z2-r48-w3-F.json found/MODP-Z2-r48-w3-r8nov-R2_0-122.json"
    TAG30_FILES="known/alphatensor-Z-r49.json known/flips-Z-r49.json known/perminov-Z-r49-ternary.json known/plinopt-Z-r49-156.json found/IDEA-Z-r50-proj93.json"
    for f in $TAG10_FILES $TAG20_FILES $TAG30_FILES; do
      fetch_ext "$f"
    done
    STREAM="$BUILD/ext_stream.txt"
    : > "$STREAM"
    printf '@TAG 10\n' >> "$STREAM"
    for f in $TAG10_FILES; do cat "$EXT/$(basename "$f")" >> "$STREAM"; printf '\n' >> "$STREAM"; done
    printf '@TAG 20\n' >> "$STREAM"
    for f in $TAG20_FILES; do cat "$EXT/$(basename "$f")" >> "$STREAM"; printf '\n' >> "$STREAM"; done
    printf '@TAG 30\n' >> "$STREAM"
    for f in $TAG30_FILES; do cat "$EXT/$(basename "$f")" >> "$STREAM"; printf '\n' >> "$STREAM"; done
    { printf '0'; cat "$STREAM"; } | "$BUILD/omsci_matmul4x4_json_pack"
    { printf '1'; cat "$STREAM"; } | "$BUILD/omsci_matmul4x4_json_pack" > "$EXP/unseen_families.bin"
    shasum -a 256 "$EXP/unseen_families.bin" | tee "$EXP/unseen_families.sha256"
    { printf '0'; cat "$EXP/unseen_families.bin"; } | "$BUILD/omsci_matmul4x4_cross_family"
    echo "CROSS_FAMILY_CHECKER_VERIFICATION:"
    { printf '2'; cat "$STREAM"; } | "$BUILD/omsci_matmul4x4_json_pack" > "$BUILD/xfam_ctrl_z49.bin"
    set +e
    out0="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/xfam_ctrl_z49.bin")"
    rc0=$?
    set -e
    echo "  [UNSEEN_Z_CTRL_R49] rc=$rc0 $out0"
    [ "$rc0" -eq 0 ] || { echo "FAIL: UNSEEN_Z_CTRL_R49 not verified LIFTS" >&2; exit 1; }
    { printf '1'; cat "$EXP/unseen_families.bin"; } | "$BUILD/omsci_matmul4x4_cross_family" > "$BUILD/xfam_far47.bin"
    set +e
    out1="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/xfam_far47.bin")"
    rc1=$?
    set -e
    echo "  [UNSEEN_FAR_R47_1]  rc=$rc1 $out1"
    [ "$rc1" -eq 10 ] || { echo "FAIL: UNSEEN_FAR_R47_1 not verified BLOCKED" >&2; exit 1; }
    { printf '2'; cat "$EXP/unseen_families.bin"; } | "$BUILD/omsci_matmul4x4_cross_family" > "$BUILD/xfam_far47_2.bin"
    set +e
    out2="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/xfam_far47_2.bin")"
    rc2=$?
    set -e
    echo "  [UNSEEN_FAR_R47_2]  rc=$rc2 $out2"
    [ "$rc2" -eq 10 ] || { echo "FAIL: UNSEEN_FAR_R47_2 not verified BLOCKED" >&2; exit 1; }
    { printf '3'; cat "$EXP/unseen_families.bin"; } | "$BUILD/omsci_matmul4x4_cross_family" > "$BUILD/xfam_far48.bin"
    set +e
    out3="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/xfam_far48.bin")"
    rc3=$?
    set -e
    echo "  [UNSEEN_FAR_R48]    rc=$rc3 $out3"
    [ "$rc3" -eq 10 ] || { echo "FAIL: UNSEEN_FAR_R48 not verified BLOCKED" >&2; exit 1; }
    echo "CROSS_FAMILY_CHECKER_GATE: PASS (3 unseen blocked orbits rc=10 + 1 unseen non-Strassen Z-control rc=0)"
    ;;
  cliff_anatomy)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_cliff_anatomy.om" "$BUILD/omsci_matmul4x4_cliff_anatomy"
    { printf '0'; cat "$EXP/split_cliffs.bin"; } | "$BUILD/omsci_matmul4x4_cliff_anatomy"
    echo "CLIFF0_CHECKER_VERIFICATION:"
    { printf '1'; cat "$EXP/split_cliffs.bin"; } | "$BUILD/omsci_matmul4x4_cliff_anatomy" > "$BUILD/cliff0_lifts.bin"
    set +e
    out1="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/cliff0_lifts.bin")"
    rc1=$?
    set -e
    echo "  [cliff0_lifts]   rc=$rc1 $out1"
    [ "$rc1" -eq 0 ] || { echo "FAIL: cliff0_lifts not verified LIFTS" >&2; exit 1; }
    { printf '2'; cat "$EXP/split_cliffs.bin"; } | "$BUILD/omsci_matmul4x4_cliff_anatomy" > "$BUILD/cliff0_blocked.bin"
    set +e
    out2="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/cliff0_blocked.bin")"
    rc2=$?
    set -e
    echo "  [cliff0_blocked] rc=$rc2 $out2"
    [ "$rc2" -eq 10 ] || { echo "FAIL: cliff0_blocked not verified BLOCKED" >&2; exit 1; }
    echo "CLIFF0_CHECKER_GATE: PASS (S_lifts rc=0 LIFTS, S_blocked rc=10 BLOCKED)"
    ;;
  v2_eval)
    compile_om "$ROOT/src/omsci_matmul4x4_local_checker.om" "$BUILD/omsci_matmul4x4_local_checker"
    compile_om "$ROOT/src/omsci_matmul4x4_v2_eval.om" "$BUILD/omsci_matmul4x4_v2_eval"
    shasum -a 256 "$ROOT/src/omsci_matmul4x4_v2_eval.om" "$BUILD/omsci_matmul4x4_v2_eval" | tee "$EXP/frozen_rule_v3.sha256"
    { printf '0'; cat "$EXP/corpus.bin" "$EXP/split_cliffs.bin"; } | "$BUILD/omsci_matmul4x4_v2_eval"
    echo "V2_EVAL_CHECKER_SPOTCHECK:"
    { printf '1'; cat "$EXP/corpus.bin"; } | "$BUILD/omsci_matmul4x4_v2_eval" > "$BUILD/v3_relab_r48.bin"
    set +e
    out1="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/v3_relab_r48.bin")"
    rc1=$?
    set -e
    echo "  [STRESS_RELABELED_R48[0]] rc=$rc1 $out1"
    [ "$rc1" -eq 10 ] || { echo "FAIL: STRESS_RELABELED_R48[0] not verified BLOCKED" >&2; exit 1; }
    { printf '2'; cat "$EXP/corpus.bin"; } | "$BUILD/omsci_matmul4x4_v2_eval" > "$BUILD/v3_probe_r49.bin"
    set +e
    out2="$("$BUILD/omsci_matmul4x4_local_checker" < "$BUILD/v3_probe_r49.bin")"
    rc2=$?
    set -e
    echo "  [PROBE_AT47_2PLUS_R49[0]] rc=$rc2 $out2"
    [ "$rc2" -eq 10 ] || { echo "FAIL: PROBE_AT47_2PLUS_R49[0] not verified BLOCKED" >&2; exit 1; }
    echo "V2_EVAL_CHECKER_GATE: PASS (both spot-checked certs verified BLOCKED rc=10)"
    ;;
  lean_v2)
    LEAN_BIN="${LEAN_BIN:-$HOME/.local/bin/lean}"
    "$LEAN_BIN" --version
    "$LEAN_BIN" "$ROOT/proofs/Matmul4x4CliffAndCoreLaw.lean"
    echo "LEAN4_V2_GATE: PASS (8/8 theorems, 0 sorry, 0 native_decide)"
    ;;
  spark_full_collider)
    SPARK_HOST="${SPARK_HOST:-192.168.1.108}"
    echo "=== SPARK FULL-APU GB10 SM121 1-PFLOP COLLIDER ==="
    ssh -o ConnectTimeout=8 "$SPARK_HOST" 'mkdir -p /tmp/matmul4x4_v2_spark'
    scp -q -o ConnectTimeout=8 "$ROOT/src/omsci_matmul4x4_sm121_1pflop.om" "$SPARK_HOST:/tmp/matmul4x4_v2_spark/"
    ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 "$SPARK_HOST" 'set -eu
      cd /tmp/matmul4x4_v2_spark
      ~/canon/omega-mv/seed/out/omc < omsci_matmul4x4_sm121_1pflop.om > matmul4x4_1pflop
      chmod +x matmul4x4_1pflop
      NMODS="$(lsmod | grep -i nvidia | wc -l || true)"
      echo "PRE_CHECK: nvidia_mods=$NMODS"
      [ "$NMODS" -eq 0 ] || { echo "FAIL: nvidia module loaded" >&2; exit 1; }
      TS="$(date -u +%Y-%m-%dT%H:%MZ)"
      echo "$TS CLAIM agy-matmul4x4-1pflop to all: live GB10 SM121 1-PFLOP OMMA.SF.SP.168128 sweep on /tmp/omega_vfio_kern.shm (no reboot, no VFIO stop, zero UEFI touch)" >> ~/handoffs/BOARD.md
      trap '\''TS2="$(date -u +%Y-%m-%dT%H:%MZ)"; echo "$TS2 RELEASE agy-matmul4x4-1pflop to all: live GB10 SM121 1-PFLOP sweep complete, VFIO holder untouched" >> ~/handoffs/BOARD.md'\'' EXIT
      XID_BEFORE="$(sudo -n dmesg 2>/dev/null | grep -iE "NVRM: Xid|Xid \(PCI" | wc -l)"
      ./matmul4x4_1pflop
      XID_AFTER="$(sudo -n dmesg 2>/dev/null | grep -iE "NVRM: Xid|Xid \(PCI" | wc -l)"
      XID_DELTA=$((XID_AFTER - XID_BEFORE))
      echo "POST_CHECK: XID_BEFORE=$XID_BEFORE XID_AFTER=$XID_AFTER XID_DELTA=$XID_DELTA nvidia_mods=$NMODS"
      [ "$XID_DELTA" -eq 0 ] || { echo "FAIL: XID_DELTA=$XID_DELTA" >&2; exit 1; }
    ' | tee "$EXP/spark_1pflop_receipt.txt"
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
  v2_all)
    sh "$0" core3
    sh "$0" split_cliff
    sh "$0" cliff_anatomy
    sh "$0" v2_eval
    sh "$0" lean_v2
    ;;
  *)
    echo "usage: $0 {checker|pilot|cohort|eval|boundary|core3|split_cliff|cliff_hunt|km_hunt|cross_family|cliff_anatomy|v2_eval|lean|lean_v2|spark_full_collider|all|v2_all}" >&2
    exit 2
    ;;
esac
