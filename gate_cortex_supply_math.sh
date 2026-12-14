#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_cortex_supply_math.sh -- Fail-closed verification gate for Cortex-Supply Math
# Pure Seeded OM-2 + POSIX sh (zero Python, zero C, zero gcc).

set -eu

REPO_ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
OMC="${OMC:-/home/drakestapleton/omega-mv/seed/out/omc}"
INSPECTOR="${INSPECTOR:-$HOME/.local/bin/omega-inspector}"
DROID="${DROID:-$HOME/.local/bin/discovery-monitor-droid}"
SRC="$REPO_ROOT/src/omsci_cortex_supply_audit.om"
BIN="$REPO_ROOT/build/omsci_cortex_supply_audit"
TSV="$REPO_ROOT/specs/cortex_supply_math.tsv"
DIR_MD="$REPO_ROOT/docs/DIRECTION.md"

TMPDIR_GATE=$(mktemp -d /tmp/gate_cortex_supply_XXXXXX)
cleanup() {
  rm -rf "$TMPDIR_GATE"
}
trap cleanup EXIT INT TERM

# Mind4D cites these decisions by line number. Keep new rows in section 8.
check_mind4d_policy_lines() {
  sed -n '87p' "$1" | grep -Fq 'Cortex-Supply Math Active Dependencies' &&
  sed -n '112p' "$1" | grep -Fq 'Papers #67-#69' &&
  sed -n '113p' "$1" | grep -Fq 'External Outreach Drafts' &&
  sed -n '114p' "$1" | grep -Fq 'DRA-714'
}
check_mind4d_policy_lines "$DIR_MD" || {
  echo "FAIL Mind4D policy references moved in DIRECTION.md. Append papers in section 8." >&2
  exit 1
}
{ printf '\n'; cat "$DIR_MD"; } >"$TMPDIR_GATE/shifted.md"
if check_mind4d_policy_lines "$TMPDIR_GATE/shifted.md"; then
  echo "FAIL shifted Mind4D policy references accepted" >&2
  exit 1
fi
echo "PASS Mind4D policy lines 87, 112-114 and shifted-file control"

echo "=== [1/7] omega-inspector strict scan on $SRC ==="
SCAN_JSON=$("$INSPECTOR" scan "$SRC" --strict --json)
echo "$SCAN_JSON"
echo "$SCAN_JSON" | grep -q '"rc":0'
echo "$SCAN_JSON" | grep -q '"verdict":"CLEAN"'
echo "$SCAN_JSON" | grep -q '"reg_over":0'
echo "$SCAN_JSON" | grep -q '"decl_after_fn":0'
echo "$SCAN_JSON" | grep -q '"eager_bounds":0'
echo "$SCAN_JSON" | grep -q '"call_cycles":0'
echo "PASS [1/7] inspector scan CLEAN"

echo "=== [2/7] Compile Pure-OM-2 auditor with pinned omc ==="
mkdir -p "$REPO_ROOT/build"
"$OMC" < "$SRC" > "${BIN}.tmp" 2> "$TMPDIR_GATE/omc.err"
chmod +x "${BIN}.tmp"
mv -f "${BIN}.tmp" "$BIN"
BIN_SHA=$(sha256sum "$BIN" | awk '{print $1}')
echo "PASS [2/7] compiled $BIN sha256=$BIN_SHA"

echo "=== [3/7] Verify all OMSC01 capsules via omega-inspector + 1-bit tamper NC (rc=61) ==="
CAP_COUNT=0
while IFS=$(printf '\t') read -r pnum tier stem pol cpath x0 sha lpath lthms doi targets; do
  if [ "$pnum" = "paper_num" ] || [ -z "$pnum" ]; then
    continue
  fi
  OUT=$("$INSPECTOR" verify-capsule "$REPO_ROOT/$cpath")
  echo "$OUT" | grep -q '"rc":0'
  echo "$OUT" | grep -q '"verdict":"PASS"'
  echo "$OUT" | grep -q "\"omh08_x0\":\"$x0\""
  CAP_COUNT=$((CAP_COUNT + 1))
done < "$TSV"
if [ "$CAP_COUNT" -lt 12 ]; then
  echo "FAIL: expected >= 12 verified capsules, got $CAP_COUNT"
  exit 1
fi

# 1-bit tamper negative control on omega-inspector verify-capsule (byte 664 -> rc=61)
TAMPER_OMP="$TMPDIR_GATE/tamper_inspector.omp"
cp "$REPO_ROOT/paper/causal_lightcone_entropy.omp" "$TAMPER_OMP"
ORIG_HEX=$(od -An -tx1 -N1 -j664 "$TAMPER_OMP" | tr -d ' \n')
FLIP_HEX=$(printf '%02x' $(( 0x$ORIG_HEX ^ 1 )))
FLIP_OCT=$(printf '%03o' "0x$FLIP_HEX")
printf '%b' "\\0$FLIP_OCT" | dd of="$TAMPER_OMP" bs=1 seek=664 count=1 conv=notrunc status=none
READ_BACK=$(od -An -tx1 -N1 -j664 "$TAMPER_OMP" | tr -d ' \n')
test "$READ_BACK" = "$FLIP_HEX"
echo "PASS one-bit mutation at offset 664 0x$ORIG_HEX -> 0x$READ_BACK"
set +e
"$INSPECTOR" verify-capsule "$TAMPER_OMP" > "$TMPDIR_GATE/tamper_insp.out" 2>&1
INSP_NC_RC=$?
set -e
if [ "$INSP_NC_RC" -ne 61 ]; then
  echo "FAIL: inspector 1-bit tamper expected rc=61, got $INSP_NC_RC"
  cat "$TMPDIR_GATE/tamper_insp.out"
  exit 1
fi
echo "PASS [3/7] $CAP_COUNT/$CAP_COUNT verify-capsule PASS + 1-bit tamper NC rc=61"

echo "=== [4/7] Positive Pure-OM-2 cortex supply audit ==="
POS_OUT=$("$BIN" "$TSV" "$DIR_MD" "$REPO_ROOT")
echo "$POS_OUT"
echo "$POS_OUT" | grep -q "CORTEX_SUPPLY_AUDIT PASS rows=$CAP_COUNT capsules=$CAP_COUNT core5=5/5 policy=OK"
echo "PASS [4/7] positive audit rc=0"

echo "=== [5/7] 4 fail-closed negative controls (rc=61, 62, 63, 64) ==="
# NC-1: 1-bit capsule flip in temp repo root -> must exit 61
NC1_ROOT="$TMPDIR_GATE/nc1_repo"
mkdir -p "$NC1_ROOT/paper"
for f in "$REPO_ROOT"/paper/*.omp; do
  ln -s "$f" "$NC1_ROOT/paper/$(basename "$f")"
done
rm -f "$NC1_ROOT/paper/causal_lightcone_entropy.omp"
cp "$TAMPER_OMP" "$NC1_ROOT/paper/causal_lightcone_entropy.omp"
set +e
"$BIN" "$TSV" "$DIR_MD" "$NC1_ROOT" > "$TMPDIR_GATE/nc1.out" 2>&1
NC1_RC=$?
set -e
if [ "$NC1_RC" -ne 61 ]; then
  echo "FAIL NC-1: expected rc=61, got $NC1_RC"
  cat "$TMPDIR_GATE/nc1.out"
  exit 1
fi
echo "PASS NC-1 (1-bit capsule flip -> rc=61)"

# NC-2a: Mutated expected_x0_hex in TSV -> must exit 62
NC2A_TSV="$TMPDIR_GATE/nc2a.tsv"
sed 's/0x9f37117b2b2e58c5/0x9f37117b2b2e58c4/' "$TSV" > "$NC2A_TSV"
set +e
"$BIN" "$NC2A_TSV" "$DIR_MD" "$REPO_ROOT" > "$TMPDIR_GATE/nc2a.out" 2>&1
NC2A_RC=$?
set -e
if [ "$NC2A_RC" -ne 62 ]; then
  echo "FAIL NC-2a (mutated x0): expected rc=62, got $NC2A_RC"
  cat "$TMPDIR_GATE/nc2a.out"
  exit 1
fi

# NC-2b: Mutated expected_omp_sha256 in TSV -> must exit 62
NC2B_TSV="$TMPDIR_GATE/nc2b.tsv"
sed 's/9f9e5d1833b3d38c085b1e8e35f7e5f36c1800ac3991ad35a2fcca9bbb0f1837/9f9e5d1833b3d38c085b1e8e35f7e5f36c1800ac3991ad35a2fcca9bbb0f1836/' "$TSV" > "$NC2B_TSV"
set +e
"$BIN" "$NC2B_TSV" "$DIR_MD" "$REPO_ROOT" > "$TMPDIR_GATE/nc2b.out" 2>&1
NC2B_RC=$?
set -e
if [ "$NC2B_RC" -ne 62 ]; then
  echo "FAIL NC-2b (mutated sha256): expected rc=62, got $NC2B_RC"
  cat "$TMPDIR_GATE/nc2b.out"
  exit 1
fi
echo "PASS NC-2 (mutated x0 & mutated sha256 -> rc=62)"

# NC-3a: Flip Combinatorics PAUSED -> ACTIVE in DIRECTION.md -> must exit 63
NC3A_DIR="$TMPDIR_GATE/nc3a_dir.md"
awk '/Combinatorics, Complexity Theory/ { sub(/`PAUSED`/, "`ACTIVE`") } { print }' "$DIR_MD" > "$NC3A_DIR"
set +e
"$BIN" "$TSV" "$NC3A_DIR" "$REPO_ROOT" > "$TMPDIR_GATE/nc3a.out" 2>&1
NC3A_RC=$?
set -e
if [ "$NC3A_RC" -ne 63 ]; then
  echo "FAIL NC-3a (Combinatorics flipped ACTIVE): expected rc=63, got $NC3A_RC"
  cat "$TMPDIR_GATE/nc3a.out"
  exit 1
fi

# NC-3b: Flip External Outreach Drafts DELETED -> ACTIVE -> must exit 63
NC3B_DIR="$TMPDIR_GATE/nc3b_dir.md"
awk '/External Outreach Drafts/ { sub(/`DELETED`/, "`ACTIVE`") } { print }' "$DIR_MD" > "$NC3B_DIR"
set +e
"$BIN" "$TSV" "$NC3B_DIR" "$REPO_ROOT" > "$TMPDIR_GATE/nc3b.out" 2>&1
NC3B_RC=$?
set -e
if [ "$NC3B_RC" -ne 63 ]; then
  echo "FAIL NC-3b (Outreach flipped): expected rc=63, got $NC3B_RC"
  cat "$TMPDIR_GATE/nc3b.out"
  exit 1
fi

# NC-3c: Flip Papers #67-#69 PAUSED -> ACTIVE -> must exit 63
NC3C_DIR="$TMPDIR_GATE/nc3c_dir.md"
awk '/Papers #67-#69/ { sub(/`PAUSED`/, "`ACTIVE`") } { print }' "$DIR_MD" > "$NC3C_DIR"
set +e
"$BIN" "$TSV" "$NC3C_DIR" "$REPO_ROOT" > "$TMPDIR_GATE/nc3c.out" 2>&1
NC3C_RC=$?
set -e
if [ "$NC3C_RC" -ne 63 ]; then
  echo "FAIL NC-3c (#67-#69 flipped): expected rc=63, got $NC3C_RC"
  cat "$TMPDIR_GATE/nc3c.out"
  exit 1
fi
echo "PASS NC-3 (Combinatorics / Outreach / #67-#69 policy tamper -> rc=63)"

# NC-4a: Missing #300 from TSV -> must exit 64
NC4A_TSV="$TMPDIR_GATE/nc4a.tsv"
awk -F'\t' '$1 != "300"' "$TSV" > "$NC4A_TSV"
set +e
"$BIN" "$NC4A_TSV" "$DIR_MD" "$REPO_ROOT" > "$TMPDIR_GATE/nc4a.out" 2>&1
NC4A_RC=$?
set -e
if [ "$NC4A_RC" -ne 64 ]; then
  echo "FAIL NC-4a (missing #300 in TSV): expected rc=64, got $NC4A_RC"
  cat "$TMPDIR_GATE/nc4a.out"
  exit 1
fi

# NC-4b: Missing #300 ACTIVE_DEPENDENCY from DIRECTION.md -> must exit 64
NC4B_DIR="$TMPDIR_GATE/nc4b_dir.md"
grep -v '| \*\*#300\*\* |' "$DIR_MD" > "$NC4B_DIR"
set +e
"$BIN" "$TSV" "$NC4B_DIR" "$REPO_ROOT" > "$TMPDIR_GATE/nc4b.out" 2>&1
NC4B_RC=$?
set -e
if [ "$NC4B_RC" -ne 64 ]; then
  echo "FAIL NC-4b (missing #300 in DIRECTION.md): expected rc=64, got $NC4B_RC"
  cat "$TMPDIR_GATE/nc4b.out"
  exit 1
fi
echo "PASS NC-4 (missing #300 in TSV & DIRECTION.md -> rc=64)"

echo "=== [6/7] Verify discovery-monitor-droid parses all 8 pillars identically on updated DIRECTION.md ==="
if [ ! -x "$DROID" ]; then
  echo "FAIL: discovery-monitor-droid missing at $DROID"
  exit 1
fi
DROID_DIR="$TMPDIR_GATE/droid_sandbox"
mkdir -p "$DROID_DIR/prep" "$DROID_DIR/state"
cat << 'BOARD_EOF' > "$DROID_DIR/board.md"
# Isolated 8-pillar parse verification board
2026-12-13T22:00:00Z | NEW | DISC-PROBE-01 | gate-test | selfplay-ai | probe_p1_selfplay | synthetic_probe=1
2026-12-13T22:00:01Z | NEW | DISC-PROBE-02 | gate-test | yang-mills | probe_p2_ym | synthetic_probe=1
2026-12-13T22:00:02Z | NEW | DISC-PROBE-03 | gate-test | bare-silicon | probe_p3_silicon | synthetic_probe=1
2026-12-13T22:00:03Z | NEW | DISC-PROBE-04 | gate-test | combinatorics | probe_p4_comb | synthetic_probe=1
2026-12-13T22:00:04Z | NEW | DISC-PROBE-05 | gate-test | number-theory | probe_p5_nt | synthetic_probe=1
2026-12-13T22:00:05Z | NEW | DISC-PROBE-06 | gate-test | quantum-sorting | probe_p6_qs | synthetic_probe=1
2026-12-13T22:00:06Z | NEW | DISC-PROBE-07 | gate-test | crypto | probe_p7_crypto | synthetic_probe=1
2026-12-13T22:00:07Z | NEW | DISC-PROBE-08 | gate-test | foundations | probe_p8_found | synthetic_probe=1
BOARD_EOF

DISCOVERY_BOARD_PATH="$DROID_DIR/board.md" \
DISCOVERY_BOARD_LOCK="$DROID_DIR/board.lock" \
PRINCIPIA_LIBRARY_JSON="$REPO_ROOT/docs/library.json" \
PRINCIPIA_DIRECTION_MD="$DIR_MD" \
DISCOVERY_PREP_ROOT="$DROID_DIR/prep" \
DISCOVERY_STATE_DIR="$DROID_DIR/state" \
DISCOVERY_SKIP_FULFILL=1 \
"$DROID" --once

check_pillar() {
  did="$1"
  pillar="$2"
  want="$3"
  if ! grep -q "TRIAGED | $did | principia-monitor-droid | $pillar | .*dir_status=$want " "$DROID_DIR/board.md"; then
    echo "FAIL discovery-monitor-droid pillar=$pillar expected dir_status=$want"
    grep "$did" "$DROID_DIR/board.md" || true
    exit 1
  fi
  echo "  OK droid pillar=$pillar -> dir_status=$want"
}

check_pillar DISC-PROBE-01 selfplay-ai ACTIVE
check_pillar DISC-PROBE-02 yang-mills ACTIVE
check_pillar DISC-PROBE-03 bare-silicon ACTIVE
check_pillar DISC-PROBE-04 combinatorics PAUSED
check_pillar DISC-PROBE-05 number-theory PAUSED
check_pillar DISC-PROBE-06 quantum-sorting PAUSED
check_pillar DISC-PROBE-07 crypto ARCHIVE
check_pillar DISC-PROBE-08 foundations ARCHIVE
echo "PASS [6/7] discovery-monitor-droid 8/8 pillars parsed identically"

echo "=== [7/7] Canonical LICENSE SHA-256 and NOTICE check ==="
LIC_SHA=$(sha256sum "$REPO_ROOT/LICENSE" | awk '{print $1}')
if [ "$LIC_SHA" != "c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2" ]; then
  echo "FAIL LICENSE SHA-256 mismatch: $LIC_SHA"
  exit 1
fi
test -s "$REPO_ROOT/NOTICE"
echo "PASS [7/7] LICENSE SHA-256 and NOTICE intact"

echo "GATE_CORTEX_SUPPLY_MATH PASS capsules=$CAP_COUNT neg_controls=4/4 droid_pillars=8/8"
