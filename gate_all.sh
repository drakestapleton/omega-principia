#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_all.sh -- Unified manifest-driven verification, prelude compiler, and reproducible-PDF runner.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
MANIFEST="$ROOT/papers.tsv"
PRELUDE="$ROOT/src/lib/omsci_prelude.om"
CANON_LICENSE_SHA="c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2"

# Pin SOURCE_DATE_EPOCH for bit-reproducible tectonic PDF builds.
if [ -z "${SOURCE_DATE_EPOCH:-}" ]; then
  SOURCE_DATE_EPOCH="$(git -C "$ROOT" log -1 --format=%ct 2>/dev/null || echo 1764451200)"
  export SOURCE_DATE_EPOCH
fi

compile_om_unit() {
  src="$1"
  out="$2"
  mkdir -p "$(dirname "$out")"
  if [ "$OS" = "Darwin" ]; then
    OMC="${OMC:-$HOME/.local/bin/omc}"
  else
    OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
  fi
  if [ ! -x "$OMC" ]; then
    echo "FAIL: omc compiler not found or not executable at $OMC" >&2
    exit 1
  fi
  if grep -q '^note @prelude omsci$' "$src"; then
    {
      if [ "$OS" = "Darwin" ]; then
        printf 'target a64macos\n'
      fi
      printf 'om2\n'
      cat "$PRELUDE"
      awk 'NR==1 && $0=="om2" { next } { print }' "$src"
    } | "$OMC" > "$out"
  else
    if [ "$OS" = "Darwin" ]; then
      { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$out"
    else
      "$OMC" < "$src" > "$out"
    fi
  fi
  chmod +x "$out"
  if [ "$OS" = "Darwin" ]; then
    codesign -s - -f "$out" >/dev/null 2>&1
  fi
}

cmd_list() {
  printf '%-20s %-30s %-44s %s\n' "SUITE_ID" "GATE_SCRIPT" "SHA256SUMS" "DESCRIPTION"
  awk -F '\t' '!/^#/ && NF>=4 { printf "%-20s %-30s %-44s %s\n", $1, $2, $3, $4 }' "$MANIFEST"
}

# The raw log manifests name files relative to their own directory.
# Other manifests use repository paths. Use the declared layout even on failure.
verify_manifest() {
  case "$1" in
    experiments/*/raw_logs/SHA256SUMS.txt)
      (cd "$ROOT/${1%/*}" && shasum -a 256 -c SHA256SUMS.txt >/dev/null) ;;
    *) (cd "$ROOT" && shasum -a 256 -c "$1" >/dev/null) ;;
  esac
}

cmd_check_sums() {
  echo "[check-sums] Verifying canonical Apache-2.0 WITH LLVM-exception LICENSE..."
  lic_sha="$(shasum -a 256 "$ROOT/LICENSE" | awk '{print $1}')"
  if [ "$lic_sha" != "$CANON_LICENSE_SHA" ]; then
    echo "FAIL: LICENSE sha256 mismatch: got $lic_sha expected $CANON_LICENSE_SHA" >&2
    exit 1
  fi
  echo "  LICENSE OK ($lic_sha)"

  total_files=0
  total_manifests=0
  while IFS="$(printf '\t')" read -r suite_id gate_script sums_file desc; do
    case "$suite_id" in
      ''|'#'*) continue ;;
    esac
    if [ "$sums_file" = "-" ]; then
      continue
    fi
    count="$(wc -l < "$ROOT/$sums_file" | tr -d ' ')"
    verify_manifest "$sums_file"
    echo "  $suite_id: $sums_file PASS ($count entries)"
    total_files=$((total_files + count))
    total_manifests=$((total_manifests + 1))
  done < "$MANIFEST"
  echo "CHECK_SUMS: PASS ($total_manifests manifests, $total_files pinned artifacts verified)"
}

cmd_prelude_test() {
  echo "[prelude-test] Compiling & running src/omsci_prelude_test.om with src/lib/omsci_prelude.om..."
  out_bin="$ROOT/build/omsci_prelude_test"
  compile_om_unit "$ROOT/src/omsci_prelude_test.om" "$out_bin"
  "$out_bin"
}

cmd_witness_prove_test() {
  echo "[witness-prove-test] Compiling & running src/omsci_witness_prove.om boundary/overflow regression..."
  prover_bin="$ROOT/build/omsci_witness_prove"
  driver_bin="$ROOT/build/omsci_witness_prove_test"
  compile_om_unit "$ROOT/src/omsci_witness_prove.om" "$prover_bin"
  compile_om_unit "$ROOT/src/omsci_witness_prove_test.om" "$driver_bin"

  nid_out="$(printf 'NID0' | "$driver_bin" | "$prover_bin")"
  { printf 'CHKN'; printf '%s\n' "$nid_out"; } | "$driver_bin"

  prv_out="$(printf 'PRV0' | "$driver_bin" | "$prover_bin")"
  { printf 'CHKP'; printf '%s\n' "$prv_out"; } | "$driver_bin"

  set +e
  printf 'OVF0' | "$driver_bin" | "$prover_bin" >/dev/null
  ovf_rc=$?
  printf 'OOB0' | "$driver_bin" | "$prover_bin" >/dev/null
  oob_rc=$?
  printf 'NOVF' | "$driver_bin" | "$prover_bin" >/dev/null
  novf_rc=$?
  set -e

  if [ "$ovf_rc" -ne 65 ] || [ "$oob_rc" -ne 63 ] || [ "$novf_rc" -ne 65 ]; then
    echo "FAIL: omsci_witness_prove boundary/overflow regression (ovf_rc=$ovf_rc oob_rc=$oob_rc novf_rc=$novf_rc)" >&2
    exit 1
  fi
  echo "OMSC01_WITNESS_PROVE_TEST: PASS max_in=1048680 ovf_rc=$ovf_rc oob_rc=$oob_rc novf_rc=$novf_rc"
}

cmd_suite() {
  target="$1"
  matched=0
  while IFS="$(printf '\t')" read -r suite_id gate_script sums_file desc; do
    case "$suite_id" in
      ''|'#'*) continue ;;
    esac
    if [ "$target" != "all" ] && [ "$suite_id" != "$target" ]; then
      continue
    fi
    matched=1
    if [ "$gate_script" = "-" ]; then
      echo "[$suite_id] No runnable gate script; verifying $sums_file..."
      verify_manifest "$sums_file"
      echo "  $suite_id PASS"
    else
      echo "[$suite_id] Running $gate_script (SOURCE_DATE_EPOCH=$SOURCE_DATE_EPOCH)..."
      case "$suite_id:$gate_script" in
        om4d02_obstructions:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --om4d02) ;;
        omega_strand_congruence:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --strand) ;;
        omega_immortal_wave1_kernel_omia:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --reflection) ;;
        weighted_batch_schedules:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --batch-schedules) ;;
        replay_requests:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --replay-requests) ;;
        ym_link_obstruction:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --ym-link) ;;
        ym_transfer_windows:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --ym-windows) ;;
        ym_loop_shadows:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --ym-windings) ;;
        qwen4_router_replay:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --router-replay) ;;
        channel_retention:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --channel-retention) ;;
        sorting_interval_counts:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --sort-intervals) ;;
        artisan_symbolic_probes:verify_node.sh) (cd "$ROOT" && sh "$gate_script" --artisan-probes) ;;
        *) (cd "$ROOT" && sh "$gate_script") ;;
      esac
    fi
  done < "$MANIFEST"
  if [ "$matched" -eq 0 ]; then
    echo "FAIL: unknown suite '$target' (run '$0 --list' to inspect papers.tsv)" >&2
    exit 1
  fi
}

case "${1:-}" in
  --list)
    cmd_list
    ;;
  --check-sums)
    cmd_check_sums
    ;;
  --prelude-test)
    cmd_prelude_test
    ;;
  --witness-prove-test)
    cmd_witness_prove_test
    ;;
  --compile)
    if [ "$#" -ne 3 ]; then
      echo "Usage: $0 --compile <src.om> <out_bin>" >&2
      exit 2
    fi
    compile_om_unit "$2" "$3"
    ;;
  --suite)
    if [ "$#" -ne 2 ]; then
      echo "Usage: $0 --suite <suite_id|all>" >&2
      exit 2
    fi
    cmd_suite "$2"
    ;;
  "")
    cmd_check_sums
    cmd_prelude_test
    cmd_witness_prove_test
    ;;
  *)
    echo "Usage: $0 [--list | --check-sums | --prelude-test | --witness-prove-test | --compile <src.om> <out_bin> | --suite <id|all>]" >&2
    exit 2
    ;;
esac
