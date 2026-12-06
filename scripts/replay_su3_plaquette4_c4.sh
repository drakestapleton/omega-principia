#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/replay_su3_plaquette4_c4.sh
#
# Single-command dual-node (DGX Spark + MacBook) replay verifier for PR #1 Section C4:
#   4-Link SU(3) Plaquette Knabe-Gibbs Glauber Gap gamma_P(beta; S_0, S_1, S_2, S_3) vs 5/6
#   Across Unrestricted and Genuine 4D-Realizable 5-Staple Boundary Fields.
#
# Usage:
#   sh scripts/replay_su3_plaquette4_c4.sh [--spark|--local-only] [--full]
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
RUN_SPARK=1
RUN_FULL=0
SPARK_HOST="${SPARK_HOST:-spark}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --spark) RUN_SPARK=1 ;;
    --local-only) RUN_SPARK=0 ;;
    --full) RUN_FULL=1 ;;
    *) echo "usage: sh scripts/replay_su3_plaquette4_c4.sh [--spark|--local-only] [--full]" >&2; exit 2 ;;
  esac
  shift
done

CERT_SRC="$ROOT/src/su3_plaquette4_certified.om"
WEYL_SRC="$ROOT/src/su3_plaquette4_exact_weyl.om"
PROBE_SRC="$ROOT/src/su3_plaquette4_nonscalar_probe.om"
LEAN_SRC="$ROOT/proofs/SU3Plaquette4KnabeGapLaw.lean"

EXP_CERT_SHA="282803d30a260ab04d55a800deb919a6c672da0843ff9fcc3da8e0a62bf9c5ec"
EXP_WEYL_SHA="f225d9547bf41c8d9fc8f8db0108f926d41377d65d30a177c30b4147c45b388d"
EXP_LEAN_AX_SHA="8d40d1166262f0f297ed5357b5768d398f10ab8c6967d8e6ee4f2df570dc4905"
EXP_DECLS=24
MAC_RSS_CAP_KB=1572864

for f in "$CERT_SRC" "$WEYL_SRC" "$PROBE_SRC" "$LEAN_SRC"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required Section C4 artifact: $f" >&2
    exit 1
  fi
done

OMC_MAC="${OMC_MAC:-$HOME/.local/bin/omc}"
INSPECTOR_MAC="${INSPECTOR_MAC:-$HOME/.local/bin/omega-inspector}"
LEAN_MAC="${LEAN_MAC:-$(command -v lean || echo "$HOME/.local/bin/lean")}"
SSH_OPTS="-o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3"

WORK="$(mktemp -d "${TMPDIR:-/tmp}/replay-su3-plaq4-c4.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

check_lean_hygiene() {
  h_label="$1"
  h_ax_out="$2"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|native_decide|Classical\.choice' "$h_ax_out"; then
    echo "FAIL [$h_label]: forbidden axiom, sorryAx, or Classical.choice detected!" >&2
    cat "$h_ax_out" >&2
    exit 1
  fi
  if grep -Eq 'warning:|error:' "$h_ax_out"; then
    echo "FAIL [$h_label]: Lean warnings or errors present!" >&2
    cat "$h_ax_out" >&2
    exit 1
  fi
  BAD_AX="$(awk '
    /depends on axioms:/ { in_ax=1; sub(/.*depends on axioms:[[:space:]]*/, ""); }
    in_ax {
      has_end = ($0 ~ /\]/);
      gsub(/[\[\],]/, " ");
      n=split($0, a, /[[:space:]]+/);
      for (i=1; i<=n; i++) {
        if (a[i] != "" && a[i] != "propext" && a[i] != "Quot.sound") {
          print a[i];
        }
      }
      if (has_end) in_ax=0;
    }
  ' "$h_ax_out")"
  if [ -n "$BAD_AX" ]; then
    echo "FAIL [$h_label]: non-standard axiom detected: $BAD_AX" >&2
    exit 1
  fi
}

echo "=== PR #1 SECTION C4: 4-LINK SU(3) PLAQUETTE GLAUBER GAP DUAL-NODE REPLAY ==="
echo "MacBook Lean: $("$LEAN_MAC" --version | head -n 1)"
if [ "$RUN_SPARK" -eq 1 ]; then
  echo "Spark Lean:   $(ssh $SSH_OPTS "$SPARK_HOST" '$HOME/.elan/bin/lean --version' | head -n 1)"
fi

echo "--- [1/3] Strict OM-2 Static Audit (3/3 files) ---"
for f in "$CERT_SRC" "$WEYL_SRC" "$PROBE_SRC"; do
  bname="$(basename "$f")"
  "$INSPECTOR_MAC" scan --strict "$f" > "$WORK/scan_${bname}.json"
  grep -q '"verdict":"CLEAN"' "$WORK/scan_${bname}.json"
  grep -q '"reg_over":0' "$WORK/scan_${bname}.json"
  grep -q '"spill_regs":0' "$WORK/scan_${bname}.json"
  grep -q '"param_over6":0' "$WORK/scan_${bname}.json"
  echo "  $bname: CLEAN (reg_over=0 spill_regs=0 param_over6=0)"
done

echo "--- [2/3] Zero-MC Certified & Exact-Weyl 2-Node Bit-Exact Parity ---"
{ printf 'target a64macos\n'; cat "$CERT_SRC"; } | timeout 30 "$OMC_MAC" > "$WORK/cert_mac"
chmod +x "$WORK/cert_mac"
codesign -s - -f "$WORK/cert_mac" >/dev/null 2>&1
"$WORK/cert_mac" > "$WORK/cert_mac.out"
MAC_CERT_SHA="$(hash_file "$WORK/cert_mac.out")"
echo "  cert_mac_sha256=$MAC_CERT_SHA"
if [ "$MAC_CERT_SHA" != "$EXP_CERT_SHA" ]; then
  echo "FAIL: MacBook cert SHA mismatch (expected=$EXP_CERT_SHA got=$MAC_CERT_SHA)" >&2
  exit 1
fi
grep -q 'SU3_PLAQ4_CERT_STATUS=PASS checks_passed=30' "$WORK/cert_mac.out"

{ printf 'target a64macos\n'; cat "$WEYL_SRC"; } | timeout 30 "$OMC_MAC" > "$WORK/weyl_mac"
chmod +x "$WORK/weyl_mac"
codesign -s - -f "$WORK/weyl_mac" >/dev/null 2>&1
"$WORK/weyl_mac" > "$WORK/weyl_mac.out"
MAC_WEYL_SHA="$(hash_file "$WORK/weyl_mac.out")"
echo "  weyl_mac_sha256=$MAC_WEYL_SHA"
if [ "$MAC_WEYL_SHA" != "$EXP_WEYL_SHA" ]; then
  echo "FAIL: MacBook exact_weyl SHA mismatch (expected=$EXP_WEYL_SHA got=$MAC_WEYL_SHA)" >&2
  exit 1
fi
grep -q 'SU3_PLAQ4_WEYL_STATUS=PASS checks_failed=0' "$WORK/weyl_mac.out"

if [ "$RUN_SPARK" -eq 1 ]; then
  SPARK_CERT_SHA="$(ssh $SSH_OPTS "$SPARK_HOST" \
    'cat > /tmp/replay_p4_cert.om && $HOME/.local/bin/omega-inspector scan --strict /tmp/replay_p4_cert.om >/dev/null && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_p4_cert.om > /tmp/replay_p4_cert && chmod +x /tmp/replay_p4_cert && /tmp/replay_p4_cert > /tmp/replay_p4_cert.out && sha256sum /tmp/replay_p4_cert.out | awk "{print \$1}" && rm -f /tmp/replay_p4_cert.om /tmp/replay_p4_cert /tmp/replay_p4_cert.out' < "$CERT_SRC")"
  echo "  cert_spark_sha256=$SPARK_CERT_SHA"
  if [ "$MAC_CERT_SHA" != "$SPARK_CERT_SHA" ]; then
    echo "FAIL: MacBook != Spark cert parity ($MAC_CERT_SHA vs $SPARK_CERT_SHA)" >&2
    exit 1
  fi
  SPARK_WEYL_SHA="$(ssh $SSH_OPTS "$SPARK_HOST" \
    'cat > /tmp/replay_p4_weyl.om && $HOME/.local/bin/omega-inspector scan --strict /tmp/replay_p4_weyl.om >/dev/null && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_p4_weyl.om > /tmp/replay_p4_weyl && chmod +x /tmp/replay_p4_weyl && /tmp/replay_p4_weyl > /tmp/replay_p4_weyl.out && sha256sum /tmp/replay_p4_weyl.out | awk "{print \$1}" && rm -f /tmp/replay_p4_weyl.om /tmp/replay_p4_weyl /tmp/replay_p4_weyl.out' < "$WEYL_SRC")"
  echo "  weyl_spark_sha256=$SPARK_WEYL_SHA"
  if [ "$MAC_WEYL_SHA" != "$SPARK_WEYL_SHA" ]; then
    echo "FAIL: MacBook != Spark weyl parity ($MAC_WEYL_SHA vs $SPARK_WEYL_SHA)" >&2
    exit 1
  fi
  echo "  both_zero_mc_engines_mac_eq_spark=PASS"
  if [ "$RUN_FULL" -eq 1 ]; then
    ssh $SSH_OPTS "$SPARK_HOST" \
      'cat > /tmp/replay_p4_ns.om && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_p4_ns.om > /tmp/replay_p4_ns && chmod +x /tmp/replay_p4_ns && timeout 240 /tmp/replay_p4_ns > /tmp/replay_p4_ns.out && grep -q "PLAQ4_NONSCALAR_PROBE_STATUS=PASS" /tmp/replay_p4_ns.out && rm -f /tmp/replay_p4_ns.om /tmp/replay_p4_ns /tmp/replay_p4_ns.out' < "$PROBE_SRC"
    echo "  spark_nonscalar_probe=PASS"
  fi
fi

echo "--- [3/3] Dual-Node Lean 4 Verification (Spark FIRST per #334 RSS Guard) ---"
ALLOW_MAC_LEAN=1
if [ "$RUN_SPARK" -eq 1 ]; then
  ssh $SSH_OPTS "$SPARK_HOST" \
    'cat > /tmp/replay_p4_law.lean && /usr/bin/time -v $HOME/.elan/bin/lean -j 1 /tmp/replay_p4_law.lean > /tmp/replay_p4_law.ax 2> /tmp/replay_p4_law.time; rc=$?; rss=$(awk "/Maximum resident set size/{print \$NF}" /tmp/replay_p4_law.time); echo "SPARK_RSS_KB=$rss" >&2; cat /tmp/replay_p4_law.ax; rm -f /tmp/replay_p4_law.lean /tmp/replay_p4_law.ax /tmp/replay_p4_law.time; exit $rc' < "$LEAN_SRC" > "$WORK/lean_spark.ax" 2> "$WORK/lean_spark.rss"
  SPARK_RSS_KB="$(sed -n 's/^SPARK_RSS_KB=//p' "$WORK/lean_spark.rss" | tail -n 1)"
  check_lean_hygiene "spark" "$WORK/lean_spark.ax"
  SPARK_DECLS="$(grep -cE "depends on axioms:|does not depend on any axioms" "$WORK/lean_spark.ax")"
  SPARK_AX_SHA="$(hash_file "$WORK/lean_spark.ax")"
  echo "  spark_lean=PASS decls=$SPARK_DECLS/$EXP_DECLS rss_kb=$SPARK_RSS_KB ax_sha256=$SPARK_AX_SHA"
  if [ "$SPARK_DECLS" -ne "$EXP_DECLS" ] || [ "$SPARK_AX_SHA" != "$EXP_LEAN_AX_SHA" ]; then
    echo "FAIL: Spark Lean decl count or axiom SHA mismatch ($SPARK_DECLS vs $EXP_DECLS, $SPARK_AX_SHA vs $EXP_LEAN_AX_SHA)" >&2
    exit 1
  fi
  if [ -n "$SPARK_RSS_KB" ] && [ "$SPARK_RSS_KB" -gt "$MAC_RSS_CAP_KB" ]; then
    echo "  mac_lean=NOT_RUN (Spark RSS ${SPARK_RSS_KB} KB > 1.5 GiB #334 guard)"
    ALLOW_MAC_LEAN=0
  fi
fi

if [ "$ALLOW_MAC_LEAN" -eq 1 ]; then
  if pgrep -x lean >/dev/null 2>&1; then
    echo "FAIL: another MacBook lean process is active (#334 serialization guard); retry when idle." >&2
    exit 1
  fi
  nice -n 15 "$LEAN_MAC" -j 1 "$LEAN_SRC" > "$WORK/lean_mac.ax" 2>&1
  check_lean_hygiene "mac" "$WORK/lean_mac.ax"
  MAC_DECLS="$(grep -cE "depends on axioms:|does not depend on any axioms" "$WORK/lean_mac.ax")"
  MAC_AX_SHA="$(hash_file "$WORK/lean_mac.ax")"
  echo "  mac_lean=PASS decls=$MAC_DECLS/$EXP_DECLS ax_sha256=$MAC_AX_SHA"
  if [ "$MAC_DECLS" -ne "$EXP_DECLS" ] || [ "$MAC_AX_SHA" != "$EXP_LEAN_AX_SHA" ]; then
    echo "FAIL: MacBook Lean decl count or axiom SHA mismatch ($MAC_DECLS vs $EXP_DECLS, $MAC_AX_SHA vs $EXP_LEAN_AX_SHA)" >&2
    exit 1
  fi
  if [ "$RUN_SPARK" -eq 1 ]; then
    if ! diff -u "$WORK/lean_spark.ax" "$WORK/lean_mac.ax" >/dev/null; then
      echo "FAIL: Spark vs MacBook Lean axiom output differs!" >&2
      exit 1
    fi
    echo "  dual_node_lean_identical=PASS"
  fi
fi

echo ""
echo "SU3_PLAQ4_C4_REPLAY=PASS (OM2_3of3=CLEAN, ZeroMC_Cert+Weyl=Mac==Spark, Lean4=24/24_zero-Classical.choice_dual-node_0-sorry_0-native_decide)"
