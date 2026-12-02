#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/publish_holon_external_audit.sh -- Publish OMSC01 CIRISAI/CIRISHolon external audit to live Zenodo
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

sh scripts/gate_holon_external_audit.sh
sh publish_bundle.sh --zenodo-only holon_external_audit HolonExternalAuditLaw.lean
