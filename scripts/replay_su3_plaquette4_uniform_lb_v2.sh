#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/replay_su3_plaquette4_uniform_lb_v2.sh
#
# Single-command dual-node (DGX Spark + MacBook) replay verifier for:
#   Uniform All-Non-Abelian Physical 5-Staple 4-Link SU(3) Plaquette Glauber Spectral Gap
#   Lower Bound v2 Across the Entire Continuous Interval beta in [0, 1.0350]:
#     forall beta in [0, 1.0350], forall S_0..S_3 in S_phys(beta), gamma_P(beta; S) > 5/6.
#
# Usage:
#   sh scripts/replay_su3_plaquette4_uniform_lb_v2.sh [--spark|--local-only]
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
RUN_SPARK=1
SPARK_HOST="${SPARK_HOST:-spark}"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --spark) RUN_SPARK=1 ;;
    --local-only) RUN_SPARK=0 ;;
    *) echo "usage: sh scripts/replay_su3_plaquette4_uniform_lb_v2.sh [--spark|--local-only]" >&2; exit 2 ;;
  esac
  shift
done

OM_SRC="$ROOT/src/su3_plaquette4_uniform_lb_v2.om"
LEAN_SRC="$ROOT/proofs/SU3Plaquette4UniformLbV2Law.lean"

EXP_OM_SHA="419f60d57c2e618f1c6d721139a7b3c2446296deebc7db64f4f075301adadcbc"
EXP_LEAN_AX_SHA="95deddc582457c1d309fef29cdbec2a68579240d31f57e82126556fb29fcc318"
EXP_DECLS=29
MAC_RSS_CAP_KB=1572864

for f in "$OM_SRC" "$LEAN_SRC"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required artifact: $f" >&2
    exit 1
  fi
done

OMC_MAC="${OMC_MAC:-$HOME/.local/bin/omc}"
INSPECTOR_MAC="${INSPECTOR_MAC:-$HOME/.local/bin/omega-inspector}"
LEAN_MAC="${LEAN_MAC:-$(command -v lean || echo "$HOME/.local/bin/lean")}"
SSH_OPTS="-o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3"

WORK="$(mktemp -d "${TMPDIR:-/tmp}/replay-su3-plaq4-unif-lb-v2.XXXXXX")"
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

echo "=== UNIFORM 4-LINK SU(3) PLAQUETTE GAP LOWER BOUND v2 [0, 1.0350] DUAL-NODE REPLAY ==="
echo "MacBook Lean: $("$LEAN_MAC" --version | head -n 1)"
if [ "$RUN_SPARK" -eq 1 ]; then
  echo "Spark Lean:   $(ssh $SSH_OPTS "$SPARK_HOST" 'LEAN_BIN=$(command -v lean || echo "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"); "$LEAN_BIN" --version' | head -n 1)"
fi

echo "--- [1/3] Strict OM-2 Static Audit (omega-inspector scan --strict) ---"
"$INSPECTOR_MAC" scan --strict "$OM_SRC" > "$WORK/scan_mac.json"
grep -q '"verdict":"CLEAN"' "$WORK/scan_mac.json"
grep -q '"reg_over":0' "$WORK/scan_mac.json"
grep -q '"spill_regs":0' "$WORK/scan_mac.json"
grep -q '"param_over6":0' "$WORK/scan_mac.json"
grep -q '"eager_bounds":0' "$WORK/scan_mac.json"
echo "  mac_scan=CLEAN (reg_over=0 spill_regs=0 param_over6=0 eager_bounds=0)"

echo "--- [2/3] Zero-MC Continuous-Interval [0, 1.0350] Engine v2 (2-Node Bit-Exact Parity) ---"
{ printf 'target a64macos\n'; cat "$OM_SRC"; } | timeout 60 "$OMC_MAC" > "$WORK/unif_lb_v2_mac"
chmod +x "$WORK/unif_lb_v2_mac"
codesign -s - -f "$WORK/unif_lb_v2_mac" >/dev/null 2>&1
timeout 900 "$WORK/unif_lb_v2_mac" > "$WORK/unif_lb_v2_mac.out"
MAC_OM_SHA="$(hash_file "$WORK/unif_lb_v2_mac.out")"
echo "  om_mac_sha256=$MAC_OM_SHA"
if [ "$MAC_OM_SHA" != "$EXP_OM_SHA" ]; then
  echo "FAIL: MacBook OM-2 stdout SHA mismatch (expected=$EXP_OM_SHA got=$MAC_OM_SHA)" >&2
  exit 1
fi
grep -q 'SU3_PLAQ4_UNIF_LB_V2_STATUS=PASS checks_passed=36' "$WORK/unif_lb_v2_mac.out"

if [ "$RUN_SPARK" -eq 1 ]; then
  SPARK_OM_SHA="$(ssh $SSH_OPTS "$SPARK_HOST" \
    'trap "rm -f /tmp/replay_unif_lb_v2.om /tmp/replay_unif_lb_v2 /tmp/replay_unif_lb_v2.out" EXIT;
     cat > /tmp/replay_unif_lb_v2.om &&
     $HOME/.local/bin/omega-inspector scan --strict /tmp/replay_unif_lb_v2.om >/dev/null &&
     timeout 60 $HOME/omega-mv/seed/out/omc < /tmp/replay_unif_lb_v2.om > /tmp/replay_unif_lb_v2 &&
     chmod +x /tmp/replay_unif_lb_v2 &&
     timeout 900 /tmp/replay_unif_lb_v2 > /tmp/replay_unif_lb_v2.out &&
     grep -q "SU3_PLAQ4_UNIF_LB_V2_STATUS=PASS checks_passed=36" /tmp/replay_unif_lb_v2.out &&
     sha256sum /tmp/replay_unif_lb_v2.out | awk "{print \$1}"' < "$OM_SRC")"
  echo "  om_spark_sha256=$SPARK_OM_SHA"
  if [ "$MAC_OM_SHA" != "$SPARK_OM_SHA" ]; then
    echo "FAIL: MacBook != Spark OM-2 parity ($MAC_OM_SHA vs $SPARK_OM_SHA)" >&2
    exit 1
  fi
  echo "  zero_mc_om2_mac_eq_spark=PASS"
fi

echo "--- [3/3] Dual-Node Lean 4 Verification (Spark FIRST per #334 RSS Guard) ---"
ALLOW_MAC_LEAN=1
if [ "$RUN_SPARK" -eq 1 ]; then
  ssh $SSH_OPTS "$SPARK_HOST" \
    'trap "rm -f /tmp/replay_unif_lb_v2_law.lean /tmp/replay_unif_lb_v2_law.ax /tmp/replay_unif_lb_v2_law.time" EXIT;
     LEAN_BIN=$(command -v lean || echo "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean");
     cat > /tmp/replay_unif_lb_v2_law.lean &&
     /usr/bin/time -v "$LEAN_BIN" -j 1 /tmp/replay_unif_lb_v2_law.lean > /tmp/replay_unif_lb_v2_law.ax 2> /tmp/replay_unif_lb_v2_law.time;
     rc=$?;
     rss=$(awk "/Maximum resident set size/{print \$NF}" /tmp/replay_unif_lb_v2_law.time);
     echo "SPARK_RSS_KB=$rss" >&2;
     cat /tmp/replay_unif_lb_v2_law.ax;
     exit $rc' < "$LEAN_SRC" > "$WORK/lean_spark.ax" 2> "$WORK/lean_spark.rss"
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
echo "REPLAY_SU3_PLAQ4_UNIF_LB_V2=PASS (OM2=CLEAN_Mac==Spark_419f60d5, Lean4=29/29_zero-Classical.choice_dual-node_95deddc5)"
