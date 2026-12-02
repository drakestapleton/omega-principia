#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/publish_holon_stabfid6b.sh -- Live Zenodo-only publisher for holon_stabfid6b
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
sh "$ROOT/scripts/gate_holon_stabfid6b.sh"
sh "$ROOT/publish_bundle.sh" --zenodo-only holon_stabfid6b HolonStabfid6bLaw.lean
