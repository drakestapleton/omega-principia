#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Build and run the pure seeded-Omega exact-integer certificate.
# usage: OMC=/path/to/omc sh run_omega_cert.sh   (x86_64 Linux; use 'target a64linux' on AArch64)
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../.." && pwd)"
OMC="${OMC:-$HOME/.local/bin/omc}"; TARGET="${OM_TARGET:-x86linux}"
OUT="${TMPDIR:-/tmp}/hidden_slow_mode_cert.$$"
{ printf 'target %s\nom2\n' "$TARGET"; cat "$ROOT/src/lib/omsci_prelude.om" "$HERE/hidden_slow_mode_cert.om"; } | "$OMC" > "$OUT"
chmod +x "$OUT"; sha256sum "$OMC" "$HERE/hidden_slow_mode_cert.om" "$OUT"
"$OUT"; rc=$?; rm -f "$OUT"; exit $rc
