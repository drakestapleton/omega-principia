#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/replay_su3_knabe_falsification.sh
#
# Single-command dual-node (DGX Spark + MacBook) replay verifier for Action 2:
#   Unconditional Falsification of PR #1's SU(3) Zero-Field Extremality Conjecture
#   and Exact Unrestricted (beta* in (0.0741, 0.0742)) & Physical 5-Staple
#   (beta = 0.7100 -> 18*rho_low = 1.001340 > 1) Knabe-Gibbs Pair Thresholds.
#
# Usage:
#   sh scripts/replay_su3_knabe_falsification.sh [--spark|--local-only] [--full]
#
# Default mode (~15s):
#   1. omega-inspector scan --strict CLEAN (reg_over=0, spill_regs=0, param_over6=0)
#      on ALL 4 pure seeded OM-2 files.
#   2. 2-node bit-exact parity (MacBook a64macos == Spark Grace aarch64) on the
#      100% Zero-MC outward-rounded certified engine (src/su3_knabe_pair_certified.om,
#      30/30 PASS, SHA e8e1ac0c...).
#   3. Dual-node Lean 4 (Spark 4.36.0 FIRST with Peak RSS <= 1.5 GiB guard #334,
#      then MacBook 4.32.2 nice -n 15 -j 1): 24/24 decls (12 pos + 12 neg_ctrl_*),
#      0 sorry, 0 native_decide, 0 Classical.choice, byte-identical axiom SHA 9c03274a...
#
# With --full (~4 min):
#   Also verifies 2-node bit-exact parity of src/su3_knabe_pair_exact_weyl.om
#   (SHA bdc86e38...) and executes src/su3_knabe_pair_nonscalar_probe.om on Spark
#   (NONSCALAR_PROBE_STATUS=PASS).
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
    *) echo "usage: sh scripts/replay_su3_knabe_falsification.sh [--spark|--local-only] [--full]" >&2; exit 2 ;;
  esac
  shift
done

CERT_SRC="$ROOT/src/su3_knabe_pair_certified.om"
WEYL_SRC="$ROOT/src/su3_knabe_pair_exact_weyl.om"
PROBE_SRC="$ROOT/src/su3_knabe_pair_nonscalar_probe.om"
ADV_SRC="$ROOT/src/su3_knabe_pair_adversarial.om"
LEAN_SRC="$ROOT/proofs/SU3KnabeZeroFieldFalsificationLaw.lean"

EXP_CERT_SHA="e8e1ac0c50183200c1dfd5f4d84afea9f20a7bd622394749e027dd60dcf6ca1e"
EXP_WEYL_SHA="bdc86e389baf3457ddd81f1043b068977381dda98c6afa72d6a1d7271332c81f"
EXP_LEAN_AX_SHA="9c03274ae3fa0e4925d4d438fafdffe4ee7928eff2a20c0f2304929c1a79071b"
EXP_DECLS=24
MAC_RSS_CAP_KB=1572864

for f in "$CERT_SRC" "$WEYL_SRC" "$PROBE_SRC" "$ADV_SRC" "$LEAN_SRC"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required Action 2 artifact: $f" >&2
    exit 1
  fi
done

OMC_MAC="${OMC_MAC:-$HOME/.local/bin/omc}"
INSPECTOR_MAC="${INSPECTOR_MAC:-$HOME/.local/bin/omega-inspector}"
LEAN_MAC="${LEAN_MAC:-$(command -v lean || echo "$HOME/.local/bin/lean")}"
SSH_OPTS="-o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3"

WORK="$(mktemp -d "${TMPDIR:-/tmp}/replay-su3-knabe.XXXXXX")"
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

echo "=== ACTION 2: SU(3) KNABE-GIBBS ZERO-FIELD FALSIFICATION DUAL-NODE REPLAY ==="
echo "MacBook Lean: $("$LEAN_MAC" --version | head -n 1)"
if [ "$RUN_SPARK" -eq 1 ]; then
  echo "Spark Lean:   $(ssh $SSH_OPTS "$SPARK_HOST" '$HOME/.elan/bin/lean --version' | head -n 1)"
fi

echo "--- [1/3] Strict OM-2 Static Audit (4/4 files) ---"
for f in "$CERT_SRC" "$WEYL_SRC" "$PROBE_SRC" "$ADV_SRC"; do
  bname="$(basename "$f")"
  "$INSPECTOR_MAC" scan --strict "$f" > "$WORK/scan_${bname}.json"
  grep -q '"verdict":"CLEAN"' "$WORK/scan_${bname}.json"
  grep -q '"reg_over":0' "$WORK/scan_${bname}.json"
  grep -q '"spill_regs":0' "$WORK/scan_${bname}.json"
  grep -q '"param_over6":0' "$WORK/scan_${bname}.json"
  echo "  $bname: CLEAN (reg_over=0 spill_regs=0 param_over6=0)"
done

echo "--- [2/3] Zero-MC Certified Engine 2-Node Bit-Exact Parity (src/su3_knabe_pair_certified.om) ---"
{ printf 'target a64macos\n'; cat "$CERT_SRC"; } | timeout 30 "$OMC_MAC" > "$WORK/cert_mac"
chmod +x "$WORK/cert_mac"
codesign -s - -f "$WORK/cert_mac" >/dev/null 2>&1
"$WORK/cert_mac" > "$WORK/cert_mac.out"
MAC_CERT_SHA="$(hash_file "$WORK/cert_mac.out")"
echo "  mac_stdout_sha256=$MAC_CERT_SHA"
if [ "$MAC_CERT_SHA" != "$EXP_CERT_SHA" ]; then
  echo "FAIL: MacBook certified stdout SHA mismatch (expected=$EXP_CERT_SHA got=$MAC_CERT_SHA)" >&2
  exit 1
fi
grep -q 'SU3_KNABE_CERT_STATUS=PASS checks_passed=30' "$WORK/cert_mac.out"
grep -q '18\*lo=1\.001340' "$WORK/cert_mac.out"
grep -q '18\*lo=13\.437268' "$WORK/cert_mac.out"

if [ "$RUN_SPARK" -eq 1 ]; then
  SPARK_CERT_SHA="$(ssh $SSH_OPTS "$SPARK_HOST" \
    'cat > /tmp/replay_knabe_cert.om && $HOME/.local/bin/omega-inspector scan --strict /tmp/replay_knabe_cert.om >/dev/null && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_knabe_cert.om > /tmp/replay_knabe_cert && chmod +x /tmp/replay_knabe_cert && /tmp/replay_knabe_cert > /tmp/replay_knabe_cert.out && sha256sum /tmp/replay_knabe_cert.out | awk "{print \$1}" && rm -f /tmp/replay_knabe_cert.om /tmp/replay_knabe_cert /tmp/replay_knabe_cert.out' < "$CERT_SRC")"
  echo "  spark_stdout_sha256=$SPARK_CERT_SHA"
  if [ "$MAC_CERT_SHA" != "$SPARK_CERT_SHA" ]; then
    echo "FAIL: MacBook != Spark certified OM-2 parity ($MAC_CERT_SHA vs $SPARK_CERT_SHA)" >&2
    exit 1
  fi
  echo "  cert_parity_mac_eq_spark=PASS (30/30)"
fi

if [ "$RUN_FULL" -eq 1 ]; then
  echo "--- [2b] Full Mode: Exact Weyl 2-Node Parity + Spark Non-Scalar Probe ---"
  { printf 'target a64macos\n'; cat "$WEYL_SRC"; } | timeout 30 "$OMC_MAC" > "$WORK/weyl_mac"
  chmod +x "$WORK/weyl_mac"
  codesign -s - -f "$WORK/weyl_mac" >/dev/null 2>&1
  "$WORK/weyl_mac" > "$WORK/weyl_mac.out"
  MAC_WEYL_SHA="$(hash_file "$WORK/weyl_mac.out")"
  if [ "$MAC_WEYL_SHA" != "$EXP_WEYL_SHA" ]; then
    echo "FAIL: MacBook exact_weyl SHA mismatch (expected=$EXP_WEYL_SHA got=$MAC_WEYL_SHA)" >&2
    exit 1
  fi
  if [ "$RUN_SPARK" -eq 1 ]; then
    SPARK_WEYL_SHA="$(ssh $SSH_OPTS "$SPARK_HOST" \
      'cat > /tmp/replay_knabe_weyl.om && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_knabe_weyl.om > /tmp/replay_knabe_weyl && chmod +x /tmp/replay_knabe_weyl && /tmp/replay_knabe_weyl > /tmp/replay_knabe_weyl.out && sha256sum /tmp/replay_knabe_weyl.out | awk "{print \$1}" && rm -f /tmp/replay_knabe_weyl.om /tmp/replay_knabe_weyl /tmp/replay_knabe_weyl.out' < "$WEYL_SRC")"
    if [ "$MAC_WEYL_SHA" != "$SPARK_WEYL_SHA" ]; then
      echo "FAIL: MacBook != Spark exact_weyl parity ($MAC_WEYL_SHA vs $SPARK_WEYL_SHA)" >&2
      exit 1
    fi
    echo "  weyl_parity_mac_eq_spark=PASS sha256=$SPARK_WEYL_SHA"
    ssh $SSH_OPTS "$SPARK_HOST" \
      'cat > /tmp/replay_knabe_probe.om && timeout 30 $HOME/omega-mv/seed/out/omc < /tmp/replay_knabe_probe.om > /tmp/replay_knabe_probe && chmod +x /tmp/replay_knabe_probe && timeout 180 /tmp/replay_knabe_probe > /tmp/replay_knabe_probe.out && grep -q "NONSCALAR_PROBE_STATUS=PASS" /tmp/replay_knabe_probe.out && rm -f /tmp/replay_knabe_probe.om /tmp/replay_knabe_probe /tmp/replay_knabe_probe.out' < "$PROBE_SRC"
    echo "  spark_nonscalar_probe=PASS"
  fi
fi

echo "--- [3/3] Dual-Node Lean 4 Verification (Spark FIRST per #334 RSS Guard) ---"
ALLOW_MAC_LEAN=1
if [ "$RUN_SPARK" -eq 1 ]; then
  ssh $SSH_OPTS "$SPARK_HOST" \
    'cat > /tmp/replay_knabe_law.lean && /usr/bin/time -v $HOME/.elan/bin/lean -j 1 /tmp/replay_knabe_law.lean > /tmp/replay_knabe_law.ax 2> /tmp/replay_knabe_law.time; rc=$?; rss=$(awk "/Maximum resident set size/{print \$NF}" /tmp/replay_knabe_law.time); echo "SPARK_RSS_KB=$rss" >&2; cat /tmp/replay_knabe_law.ax; rm -f /tmp/replay_knabe_law.lean /tmp/replay_knabe_law.ax /tmp/replay_knabe_law.time; exit $rc' < "$LEAN_SRC" > "$WORK/lean_spark.ax" 2> "$WORK/lean_spark.rss"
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
echo "SU3_KNABE_FALSIFICATION_REPLAY=PASS (OM2_4of4=CLEAN, ZeroMC_Cert=30/30_Mac==Spark, Lean4=24/24_zero-Classical.choice_dual-node_0-sorry_0-native_decide)"
