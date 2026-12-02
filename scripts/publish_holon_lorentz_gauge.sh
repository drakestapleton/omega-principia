#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/publish_holon_lorentz_gauge.sh -- Live Zenodo-only publisher for Track 3
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

sh scripts/gate_holon_lorentz_gauge.sh
sh publish_bundle.sh --zenodo-only holon_lorentz_gauge HolonLorentzGaugeLaw.lean
