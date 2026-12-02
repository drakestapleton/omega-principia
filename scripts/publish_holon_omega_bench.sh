#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/publish_holon_omega_bench.sh -- Zenodo-only OMSC01 live preprint publisher for Track 4
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
sh scripts/gate_holon_omega_bench.sh
sh publish_bundle.sh --zenodo-only "$@" holon_omega_bench proofs/HolonOmegaBenchLaw.lean
