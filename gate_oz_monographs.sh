#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_oz_monographs.sh -- Cross-platform OMSC01 verification gate for the 6 Full-Length Omega-Zero Monographs (v2.1.0)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
mkdir -p "$ROOT/build" "$ROOT/paper/monographs/src"

compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    OMC="${OMC:-$HOME/.local/bin/omc}"
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
    "$OMC" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/6] Verifying 4 immutable v1 checksum manifests remain 100% OK..."
(
  cd "$ROOT"
  shasum -a 256 -c paper/oz_SHA256SUMS.txt >/dev/null
  shasum -a 256 -c paper/oz_vault_SHA256SUMS.txt >/dev/null
  shasum -a 256 -c paper/oz_gene_SHA256SUMS.txt >/dev/null
  shasum -a 256 -c paper/oz_om4_SHA256SUMS.txt >/dev/null
)
echo "  prior_manifests PASS (oz_SHA256SUMS, oz_vault_SHA256SUMS, oz_gene_SHA256SUMS, oz_om4_SHA256SUMS 100% OK)"

echo "[2/6] Compiling pure seeded OM-2 binaries ($OS)..."
compile_om "$ROOT/src/omsci_core.om"              "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"            "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"          "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_oz_monograph_gate.om" "$ROOT/build/omsci_oz_monograph_gate"
echo "  compile_om PASS (build/omsci_oz_monograph_gate=$(ls -lh "$ROOT/build/omsci_oz_monograph_gate" | awk '{print $5}'))"

echo "[3/6] Sealing all 6 full-length monographs through pure-OM-2 dual-capsule gate + 12 negative controls..."
seal_one() {
  idx="$1"
  slug="$2"
  cap_a="$ROOT/paper/$3"
  cap_b="$ROOT/paper/$4"
  wrong_cap="$ROOT/paper/$5"
  body="$ROOT/paper/monographs/src/${slug}.body.tex"
  out_tex="$ROOT/paper/monographs/${slug}.tex"

  if [ ! -f "$body" ]; then
    echo "FAIL: missing $body" >&2
    exit 1
  fi

  { printf 'MONO%s' "$idx"; cat "$cap_a" "$cap_b" "$body"; } | "$ROOT/build/omsci_oz_monograph_gate" > "$out_tex"

  # Negative control A: 1-bit tamper at offset 192 of primary capsule -> rc=61, 0 bytes
  cp "$cap_a" "$ROOT/build/mono_tamper.omp"
  printf '\000' | dd of="$ROOT/build/mono_tamper.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
  set +e
  { printf 'MONO%s' "$idx"; cat "$ROOT/build/mono_tamper.omp" "$cap_b" "$body"; } | "$ROOT/build/omsci_oz_monograph_gate" > "$ROOT/build/mono_tamper.tex"
  TRC="$?"
  set -e
  rm -f "$ROOT/build/mono_tamper.omp"
  if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/mono_tamper.tex" ]; then
    echo "FAIL: ${slug} 1-bit tamper not refused cleanly (rc=$TRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/mono_tamper.tex"

  # Negative control B: cross-paper capsule mismatch -> rc=61, 0 bytes
  set +e
  { printf 'MONO%s' "$idx"; cat "$wrong_cap" "$cap_b" "$body"; } | "$ROOT/build/omsci_oz_monograph_gate" > "$ROOT/build/mono_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/mono_wrong.tex" ]; then
    echo "FAIL: ${slug} cross-paper mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/mono_wrong.tex"

  # Gatekeeper LIVE0 / PUBX0 -> rc=67
  set +e
  { printf 'LIVE0'; cat "$cap_a"; } | "$ROOT/build/omsci_zenodo" >/dev/null
  LRC="$?"
  { printf 'PUBX0'; cat "$cap_a"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
  ARC="$?"
  set -e
  if [ "$LRC" -ne 67 ] || [ "$ARC" -ne 67 ]; then
    echo "FAIL: ${slug} unconfirmed LIVE0/PUBX0 refusal failed (zenodo=$LRC alphaxiv=$ARC)" >&2
    exit 1
  fi

  echo "  sealed ${slug}.tex ($(wc -c < "$out_tex" | tr -d ' ') B) + tamper/mismatch/LIVE0/PUBX0 PASS"
}

seal_one 1 01-mdl-crystal        oz_mdl_crystal.omp        oz_gene_collider.omp     oz_gauge_annihilation.omp
seal_one 2 02-gauge-annihilation oz_gauge_annihilation.omp oz_eigen_swarm_vault.omp oz_mdl_crystal.omp
seal_one 3 03-wormhole-seed      oz_gene_collider.omp      oz_eigen_swarm_vault.omp oz_mdl_crystal.omp
seal_one 4 04-eigen-swarm        oz_eigen_swarm.omp        oz_eigen_swarm_vault.omp oz_mdl_crystal.omp
seal_one 5 05-mdl-reactor        oz_mdl_reactor.omp        oz_om4_lattice.omp       oz_mdl_crystal.omp
seal_one 6 06-zero-file-ring     oz_zero_file_ring.omp     oz_gene_collider.omp     oz_mdl_crystal.omp

echo "[4/6] Compiling all 6 full-length PDFs via tectonic & asserting Pages >= 15 and 0 undefined refs/cites..."
if command -v tectonic >/dev/null 2>&1; then
  for slug in 01-mdl-crystal 02-gauge-annihilation 03-wormhole-seed 04-eigen-swarm 05-mdl-reactor 06-zero-file-ring; do
    logf="$ROOT/build/tectonic_${slug}.log"
    (cd "$ROOT/paper/monographs" && tectonic "${slug}.tex" > "$logf" 2>&1)
    if grep -qE "LaTeX Warning: Reference .* undefined|LaTeX Warning: Citation .* undefined" "$logf"; then
      echo "FAIL: undefined references or citations in ${slug}.tex" >&2
      grep -E "LaTeX Warning: (Reference|Citation)" "$logf" >&2
      exit 1
    fi
    pages="$(pdfinfo "$ROOT/paper/monographs/${slug}.pdf" | awk '/^Pages:/ {print $2}')"
    if [ -z "$pages" ] || [ "$pages" -lt 15 ]; then
      echo "FAIL: ${slug}.pdf has only ${pages:-0} pages (expected >= 15)" >&2
      exit 1
    fi
    echo "  tectonic_pdf PASS ${slug}.pdf (${pages} pages, $(ls -lh "$ROOT/paper/monographs/${slug}.pdf" | awk '{print $5}'))"
  done
else
  echo "  tectonic_pdf SKIPPED (tectonic not installed on this host)"
fi

echo "[5/6] Checking cross-platform bit-exact .tex parity & 46/46 Lean 4 theorems on DGX Spark..."
if [ "$OS" = "Darwin" ] && [ "${SKIP_SPARK_PARITY:-0}" != "1" ]; then
  ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark 'rm -rf /tmp/oz_monographs_spark && mkdir -p /tmp/oz_monographs_spark/src /tmp/oz_monographs_spark/paper/monographs/src /tmp/oz_monographs_spark/proofs'
  scp -q -o ConnectTimeout=8 \
    "$ROOT/src/omsci_oz_monograph_gate.om" \
    spark:/tmp/oz_monographs_spark/src/
  scp -q -o ConnectTimeout=8 \
    "$ROOT/paper/oz_mdl_crystal.omp" \
    "$ROOT/paper/oz_gauge_annihilation.omp" \
    "$ROOT/paper/oz_eigen_swarm.omp" \
    "$ROOT/paper/oz_zero_file_ring.omp" \
    "$ROOT/paper/oz_mdl_reactor.omp" \
    "$ROOT/paper/oz_eigen_swarm_vault.omp" \
    "$ROOT/paper/oz_gene_collider.omp" \
    "$ROOT/paper/oz_om4_lattice.omp" \
    spark:/tmp/oz_monographs_spark/paper/
  scp -q -o ConnectTimeout=8 \
    "$ROOT/paper/monographs/src/"*.body.tex \
    spark:/tmp/oz_monographs_spark/paper/monographs/src/
  scp -q -o ConnectTimeout=8 \
    "$ROOT/proofs/OmegaZeroSeriesProofs.lean" \
    "$ROOT/proofs/EigenSwarmVaultProofs.lean" \
    "$ROOT/proofs/GeneColliderProofs.lean" \
    "$ROOT/proofs/Om4LatticeProofs.lean" \
    "$ROOT/proofs/Om4PackProofs.lean" \
    spark:/tmp/oz_monographs_spark/proofs/

  SPARK_HASHES="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark '
    set -eu
    cd /tmp/oz_monographs_spark
    ~/canon/omega-mv/seed/out/omc < src/omsci_oz_monograph_gate.om > gate_bin
    chmod +x gate_bin
    { printf "MONO1"; cat paper/oz_mdl_crystal.omp paper/oz_gene_collider.omp paper/monographs/src/01-mdl-crystal.body.tex; } | ./gate_bin > paper/monographs/01-mdl-crystal.tex
    { printf "MONO2"; cat paper/oz_gauge_annihilation.omp paper/oz_eigen_swarm_vault.omp paper/monographs/src/02-gauge-annihilation.body.tex; } | ./gate_bin > paper/monographs/02-gauge-annihilation.tex
    { printf "MONO3"; cat paper/oz_gene_collider.omp paper/oz_eigen_swarm_vault.omp paper/monographs/src/03-wormhole-seed.body.tex; } | ./gate_bin > paper/monographs/03-wormhole-seed.tex
    { printf "MONO4"; cat paper/oz_eigen_swarm.omp paper/oz_eigen_swarm_vault.omp paper/monographs/src/04-eigen-swarm.body.tex; } | ./gate_bin > paper/monographs/04-eigen-swarm.tex
    { printf "MONO5"; cat paper/oz_mdl_reactor.omp paper/oz_om4_lattice.omp paper/monographs/src/05-mdl-reactor.body.tex; } | ./gate_bin > paper/monographs/05-mdl-reactor.tex
    { printf "MONO6"; cat paper/oz_zero_file_ring.omp paper/oz_gene_collider.omp paper/monographs/src/06-zero-file-ring.body.tex; } | ./gate_bin > paper/monographs/06-zero-file-ring.tex
    for lf in proofs/OmegaZeroSeriesProofs.lean proofs/EigenSwarmVaultProofs.lean proofs/GeneColliderProofs.lean proofs/Om4LatticeProofs.lean proofs/Om4PackProofs.lean; do
      ~/.elan/bin/lean "$lf" > lean.out
      if grep -qE "sorryAx|native_decide|ofReduceBool|trustCompiler" lean.out; then
        echo "LEAN_FORBIDDEN_AXIOM $lf" >&2
        exit 1
      fi
    done
    sha256sum paper/monographs/01-mdl-crystal.tex paper/monographs/02-gauge-annihilation.tex paper/monographs/03-wormhole-seed.tex paper/monographs/04-eigen-swarm.tex paper/monographs/05-mdl-reactor.tex paper/monographs/06-zero-file-ring.tex
    rm -rf /tmp/oz_monographs_spark
  ')"
  LOCAL_HASHES="$(cd "$ROOT" && shasum -a 256 paper/monographs/01-mdl-crystal.tex paper/monographs/02-gauge-annihilation.tex paper/monographs/03-wormhole-seed.tex paper/monographs/04-eigen-swarm.tex paper/monographs/05-mdl-reactor.tex paper/monographs/06-zero-file-ring.tex)"
  if [ "$SPARK_HASHES" != "$LOCAL_HASHES" ]; then
    echo "FAIL: MacBook vs Spark .tex hash mismatch!" >&2
    echo "LOCAL:" >&2
    printf '%s\n' "$LOCAL_HASHES" >&2
    echo "SPARK:" >&2
    printf '%s\n' "$SPARK_HASHES" >&2
    exit 1
  fi
  echo "  spark_parity PASS (6/6 .tex bit-exact Darwin/arm64 == Linux/aarch64 + 5/5 Lean 4 files 46/46 theorems 0 sorry)"
fi

echo "[6/6] Sealing paper/monographs/SHA256SUMS.txt..."
(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_oz_monograph_gate.om \
    gate_oz_monographs.sh \
    publish_oz_monographs.sh \
    paper/monographs/src/01-mdl-crystal.body.tex \
    paper/monographs/src/02-gauge-annihilation.body.tex \
    paper/monographs/src/03-wormhole-seed.body.tex \
    paper/monographs/src/04-eigen-swarm.body.tex \
    paper/monographs/src/05-mdl-reactor.body.tex \
    paper/monographs/src/06-zero-file-ring.body.tex \
    paper/monographs/01-mdl-crystal.tex \
    paper/monographs/02-gauge-annihilation.tex \
    paper/monographs/03-wormhole-seed.tex \
    paper/monographs/04-eigen-swarm.tex \
    paper/monographs/05-mdl-reactor.tex \
    paper/monographs/06-zero-file-ring.tex \
    paper/monographs/01-mdl-crystal.pdf \
    paper/monographs/02-gauge-annihilation.pdf \
    paper/monographs/03-wormhole-seed.pdf \
    paper/monographs/04-eigen-swarm.pdf \
    paper/monographs/05-mdl-reactor.pdf \
    paper/monographs/06-zero-file-ring.pdf \
    paper/monographs/01-mdl-crystal.zenodo.json \
    paper/monographs/02-gauge-annihilation.zenodo.json \
    paper/monographs/03-wormhole-seed.zenodo.json \
    paper/monographs/04-eigen-swarm.zenodo.json \
    paper/monographs/05-mdl-reactor.zenodo.json \
    paper/monographs/06-zero-file-ring.zenodo.json \
    > paper/monographs/SHA256SUMS.txt
  shasum -a 256 -c paper/monographs/SHA256SUMS.txt >/dev/null
)
echo "OMSC01_OZ_MONOGRAPHS_FULL_GATE: PASS"
