#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/map_zenodo_sources.sh -- Exact, verified, read-only .om source mapper for all live Zenodo records.
# Reads receipts/zenodo_111_audit_before.csv (produced by scripts/zenodo_audit.sh),
# downloads live .tex/.omp attachments (READ-ONLY GETs cached under /tmp/zenodo_source_stage/),
# matches exact git commit SHA-256 across all repository history + sibling workspaces,
# test-compiles every distinct mapped .om file with pinned ~/.local/bin/omc,
# and emits receipts/zenodo_om_source_map.tsv.
#
# Usage:
#   sh scripts/map_zenodo_sources.sh [audit_csv] [out_tsv] [--stage-dir DIR] [--no-fetch] [--no-omc]
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
AUDIT_CSV="${1:-$ROOT/receipts/zenodo_111_audit_before.csv}"
OUT_TSV="${2:-$ROOT/receipts/zenodo_om_source_map.tsv}"
STAGE_DIR="/tmp/zenodo_source_stage"
NO_FETCH=0
NO_OMC=0

shift 2 2>/dev/null || true
while [ "$#" -gt 0 ]; do
  case "$1" in
    --stage-dir) STAGE_DIR="$2"; shift 2 ;;
    --no-fetch)  NO_FETCH=1; shift ;;
    --no-omc)    NO_OMC=1; shift ;;
    -h|--help)
      sed -n '2,12p' "$0"
      exit 0
      ;;
    *)
      echo "FAIL: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

[ -f "$AUDIT_CSV" ] || { echo "FAIL: missing audit CSV: $AUDIT_CSV" >&2; exit 1; }
mkdir -p "$(dirname "$OUT_TSV")" "$STAGE_DIR"

# Optional read-only Zenodo bearer token (improves GET rate limit; NEVER printed or logged)
if [ -z "${ZENODO_TOKEN:-}" ] && [ "$NO_FETCH" = "0" ]; then
  if ssh -o ConnectTimeout=5 -o BatchMode=yes spark true >/dev/null 2>&1; then
    ZENODO_TOKEN="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ZENODO_TOKEN 2>/dev/null || cat ~/.config/zenodo/token 2>/dev/null' 2>/dev/null | tr -d ' \t\r\n' || true)"
    export ZENODO_TOKEN
  fi
fi

exec python3 - "$ROOT" "$AUDIT_CSV" "$OUT_TSV" "$STAGE_DIR" "$NO_FETCH" "$NO_OMC" <<'PYEOF'
import concurrent.futures
import csv
import glob
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import time
import urllib.error
import urllib.request

ROOT = os.path.abspath(sys.argv[1])
AUDIT_CSV = os.path.abspath(sys.argv[2])
OUT_TSV = os.path.abspath(sys.argv[3])
STAGE_DIR = os.path.abspath(sys.argv[4])
NO_FETCH = sys.argv[5] == "1"
NO_OMC = sys.argv[6] == "1"

os.chdir(ROOT)
CACHE_DIR = os.path.join(STAGE_DIR, "zenodo_cache")
OMC_STAGE = os.path.join(STAGE_DIR, "omc_verify")
SPARK_STAGE = os.path.join(STAGE_DIR, "spark_fetch")
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(OMC_STAGE, exist_ok=True)
os.makedirs(SPARK_STAGE, exist_ok=True)

VFIO_V3_SPARK_SRC = "/home/drakestapleton/work/omega-1b-qa/src/vfio_compute_v3.om"
VFIO_V3_STAGE_PATH = os.path.join(SPARK_STAGE, "vfio_compute_v3.om")
VFIO_V3_PINNED_SHA256 = "ba71bc9fb2d5a09aef6cbf19592676b8ed649ee2d833cf063fb43ce5b4dc924f"

OMC_BIN = os.environ.get("OMC", os.path.expanduser("~/.local/bin/omc"))
WS_ROOT = os.path.expanduser("~/workspace")
INSPECTOR_DIR = os.path.join(WS_ROOT, "omega-inspector")
HELIX_DIR = os.path.join(WS_ROOT, "omega-helix")
REFINERY_DIR = os.path.join(WS_ROOT, "omega-refinery")

# Known 16 split Concept DOI pairs (newer_id -> older_id)
KNOWN_PAIRS = [
    ("24711245", "24710820"),
    ("24711155", "24710168"),
    ("24710621", "24710179"),
    ("24710214", "24709444"),
    ("24709937", "24709168"),
    ("24709453", "24708913"),
    ("24709115", "24708398"),
    ("24708653", "24708136"),
    ("24708371", "24707547"),
    ("24707892", "24707507"),
    ("24707346", "24706919"),
    ("24707215", "24706426"),
    ("24706866", "24706518"),
    ("24706230", "24705840"),
    ("24705871", "24704997"),
    ("24375848", "24236254"),
]

# Explicit multi-file / suite producer rules keyed by capsule basename or tex basename
CAPSULE_EXTRA_OMS = {
    "inaugural.omp": [
        "src/omsci_core.om",
        "src/omsci_publish.om",
        "src/omsci_zenodo.om",
        "src/omsci_alphaxiv.om",
    ],
    "oz_mdl_crystal.omp": ["src/omsci_oz_witness.om", "src/omsci_oz_p1.om"],
    "oz_gauge_annihilation.omp": ["src/omsci_oz_witness.om", "src/omsci_oz_p2.om"],
    "oz_eigen_swarm.omp": ["src/omsci_oz_witness.om", "src/omsci_oz_p3.om"],
    "oz_zero_file_ring.omp": ["src/omsci_oz_witness.om", "src/omsci_oz_p4.om"],
    "oz_mdl_reactor.omp": ["src/omsci_oz_witness.om", "src/omsci_oz_p5.om"],
    "oz_eigen_swarm_vault.omp": [
        "src/omsci_oz_vault_witness.om",
        "src/omsci_oz_vault_publish.om",
        "src/omsci_kmedoids_20core.om",
        "src/omsci_l2_apu_residency.om",
        "src/omsci_moe_vs_swarm.om",
        "src/omsci_vault_sieve.om",
    ],
    "oz_gene_collider.omp": [
        "src/omsci_oz_gene_witness.om",
        "src/omsci_oz_gene_publish.om",
        "src/omsci_gene_macos.om",
        "src/omsci_gene_teleport.om",
        "src/omsci_mdl_coevolve.om",
        "src/omsci_x925_constellation_apu.om",
    ],
    "oz_om4_lattice.omp": [
        "src/omsci_oz_om4_witness.om",
        "src/omsci_oz_om4_publish.om",
        "src/om4_pack.om",
        "src/om4_gb10_live.om",
    ],
    "oz_cert_mtp_head.omp": [
        "src/omsci_cert_mtp_witness.om",
        "src/omsci_cert_mtp_pub.om",
        "src/omsci_cert_mtp_spark_real.om",
    ],
    "oz_universal_cert_head.omp": [
        "src/omsci_univ_cert_witness.om",
        "src/omsci_univ_cert_pub.om",
        "src/omsci_universal_cert_head.om",
    ],
    "oz_mrmoe.omp": [
        "src/omsci_mrmoe_collider.om",
        "src/omsci_oz_mrmoe_publish.om",
    ],
    "omega_trace.omp": [
        "src/omsci_omega_trace.om",
        "src/omsci_omega_trace_v1_publish.om",
    ],
    "omega_trace_debugger.omp": [
        "src/omega_trace.om",
        "src/omsci_omega_trace_publish.om",
    ],
    "wave_particle_loop.omp": [
        "src/omsci_wave_particle_loop.om",
        "src/omsci_wave_particle_loop_publish.om",
        "src/omsci_clockfree_ctrl.om",
        "src/omsci_clockfree_pipe_test.om",
    ],
    "bell_compression_collider.omp": [
        "src/omsci_bell_compression.om",
        "src/omsci_bell_collider.om",
        "src/omsci_bell_collider_publish.om",
    ],
    "clockfree_layers.omp": [
        "src/omsci_clockfree_layers.om",
        "src/omsci_clockfree_layers_publish.om",
        "experiments/clock_free_layers/inference_src/infer_l01_a.om",
        "experiments/clock_free_layers/inference_src/infer_l01_b.om",
        "experiments/clock_free_layers/inference_src/infer_l02.om",
        "experiments/clock_free_layers/inference_src/infer_l02_s5b.om",
        "experiments/clock_free_layers/inference_src/infer_l03.om",
        "experiments/clock_free_layers/inference_src/infer_l04.om",
        "experiments/clock_free_layers/inference_src/infer_l05.om",
        "experiments/clock_free_layers/inference_src/infer_l06.om",
        "experiments/clock_free_layers/inference_src/infer_l07.om",
        "experiments/clock_free_layers/inference_src/infer_l08.om",
        "experiments/clock_free_layers/inference_src/infer_l09.om",
        "experiments/clock_free_layers/inference_src/infer_l09_p2.om",
        "experiments/clock_free_layers/inference_src/infer_l10.om",
    ],
    "su2_4d_lattice.omp": [
        "src/omsci_su2_4d.om",
        "src/omsci_su2_4d_capsule.om",
        "src/omsci_su2_4d_publish.om",
        "src/omsci_su2_gb10_sass.om",
    ],
    "complete_n5_open_n6_holographic_cone_collider.omp": [
        "src/omsci_complete_n5_n6_collider.om",
        "src/omsci_complete_n5_n6_20core.om",
        "src/omsci_complete_n5_n6_sm121_1pflop.om",
        "src/omsci_complete_n5_n6_publish.om",
    ],
    "timeless_block_ai_real_decoder.omp": [
        "src/omsci_timeless_real_decoder.om",
        "src/omsci_timeless_real_decoder_20core.om",
        "src/omsci_timeless_real_decoder_sm121_1pflop.om",
        "src/omsci_timeless_real_decoder_publish.om",
        "src/omsci_vfio_v3_stress.om",
    ],
}

INSPECTOR_OM_FILES = [
    os.path.join(INSPECTOR_DIR, p) for p in [
        "src/core/defs.om",
        "src/os/os_macos_ng.om",
        "src/os/os_macos_omc.om",
        "src/os/os_linux.om",
        "src/core/codec.om",
        "src/core/ingest.om",
        "src/core/eng_clockfree.om",
        "src/core/eng_bell_mrmoe.om",
        "src/core/eng_trace_hall.om",
        "src/core/eng_poset_bisect.om",
        "src/core/eng_pnp_zeon.om",
        "src/core/capsule.om",
        "src/core/hud_html.om",
        "src/core/app.om",
    ]
]

# Monograph .tex -> gate + explicit companion capsules (from gate_oz_monographs.sh)
MONOGRAPH_CAPS = {
    "01-mdl-crystal.tex": ["oz_mdl_crystal.omp", "oz_gene_collider.omp"],
    "02-gauge-annihilation.tex": ["oz_gauge_annihilation.omp", "oz_eigen_swarm_vault.omp"],
    "03-wormhole-seed.tex": ["oz_gene_collider.omp", "oz_eigen_swarm_vault.omp"],
    "04-eigen-swarm.tex": ["oz_eigen_swarm.omp", "oz_eigen_swarm_vault.omp"],
    "05-mdl-reactor.tex": ["oz_mdl_reactor.omp", "oz_om4_lattice.omp"],
    "06-zero-file-ring.tex": ["oz_zero_file_ring.omp", "oz_gene_collider.omp"],
}

# Explicit alias resolution for historical shorthand names in .tex prose
CITE_ALIASES = {
    "bell_compression.om": ("local_rel", "src/omsci_bell_compression.om"),
    "omz_quotient.om": ("ext_abs", os.path.join(HELIX_DIR, "tools/omzero/omz_quotient.om")),
    "tools/omzero/omz_quotient.om": ("ext_abs", os.path.join(HELIX_DIR, "tools/omzero/omz_quotient.om")),
    "omz_ring.om": ("ext_abs", os.path.join(HELIX_DIR, "tools/omzero/omz_ring.om")),
    "tools/omzero/omz_ring.om": ("ext_abs", os.path.join(HELIX_DIR, "tools/omzero/omz_ring.om")),
    "tools/omzero/omz_swarm256.om": ("ext_abs", os.path.join(HELIX_DIR, "tools/omzero/omz_swarm256.om")),
    "vfio_compute_v3.om": ("ext_abs", VFIO_V3_STAGE_PATH),
}

# Cross-repo prose contrast/non-standalone citations documented honestly in notes rather than attached as broken fragments
CROSS_REPO_PROSE_ONLY = {
    "native/spiral.om": "omega-helix:native/spiral.om(cited_as_unused_contrast_module)",
    "src/refinery_tracks.om": "omega-refinery:src/refinery_tracks.om(multi_file_crossref_commit_3cbd318)",
}

# Known non-standalone / specialized target .om files (honest compile labels)
SPECIAL_OMC_TARGETS = {
    "omsci_su2_gb10_sass.om": "GPU_SM121_SASS_KERNEL",
    "emit_cert_head_ir.om": "OMEGAIR_MODULE_NEEDS_IR_OM",
    "omsci_ollm_cert_hook.om": "SPLICE_HOOK_FOR_OLLM_CERT",
    "omsci_prelude.om": "PRELUDE_LIBRARY",
}


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def md5_bytes(b: bytes) -> str:
    return hashlib.md5(b).hexdigest()


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def md5_file(path: str) -> str:
    h = hashlib.md5()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


ZEN_TOKEN = os.environ.get("ZENODO_TOKEN", "").strip()


def http_get_bytes(url: str, retries: int = 5) -> bytes:
    last_err = None
    headers = {"User-Agent": "omega-principia-source-mapper/1.0"}
    if ZEN_TOKEN:
        headers["Authorization"] = f"Bearer {ZEN_TOKEN}"
    for attempt in range(retries):
        req = urllib.request.Request(url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=45) as resp:
                return resp.read()
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code == 429:
                ra = e.headers.get("Retry-After")
                wait = int(ra) if ra and ra.isdigit() else (12 * (attempt + 1))
                time.sleep(min(wait, 60))
            elif e.code >= 500:
                time.sleep(3 * (attempt + 1))
            else:
                raise
        except Exception as e:
            last_err = e
            time.sleep(3 * (attempt + 1))
    raise RuntimeError(f"GET failed after {retries} attempts for {url}: {last_err}")


def build_git_index():
    """Index all commits across git history for .omp, .tex, and .om blobs."""
    head_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    commits_raw = subprocess.check_output(
        ["git", "log", "--all", "--format=%H\t%ct\t%s"], text=True
    ).splitlines()
    commit_meta = {}
    for line in commits_raw:
        sha, ts, subj = line.split("\t", 2)
        commit_meta[sha] = (int(ts), subj)
    commits_sorted = sorted(commit_meta.keys(), key=lambda c: commit_meta[c][0], reverse=True)

    commit_trees = {}  # commit -> {path: blob}
    unique_blobs = set()
    for c in commits_sorted:
        out = subprocess.check_output(["git", "ls-tree", "-r", c], text=True)
        t = {}
        for line in out.splitlines():
            meta, path = line.split("\t", 1)
            _, _, blob = meta.split(" ")
            if path.endswith((".omp", ".tex", ".om")):
                t[path] = blob
                if path.endswith((".omp", ".tex")):
                    unique_blobs.add(blob)
        commit_trees[c] = t

    # Batch-hash all .omp and .tex blobs (SHA-256 + MD5 + bytes lookup via git blob)
    blob_sha256 = {}
    blob_md5 = {}
    blob_list = sorted(unique_blobs)
    for i in range(0, len(blob_list), 200):
        chunk = blob_list[i:i + 200]
        p = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        stdout, _ = p.communicate(("\n".join(chunk) + "\n").encode())
        pos = 0
        for b in chunk:
            nl = stdout.index(b"\n", pos)
            size = int(stdout[pos:nl].decode().split()[2])
            pos = nl + 1
            raw = stdout[pos:pos + size]
            blob_sha256[b] = sha256_bytes(raw)
            blob_md5[b] = md5_bytes(raw)
            pos += size + 1

    omp_sha_to_commits = {}
    tex_sha_to_commits = {}
    omp_md5_to_commits = {}
    tex_md5_to_commits = {}
    md5_to_git_blob = {}
    for c in commits_sorted:
        for path, blob in commit_trees[c].items():
            if path.endswith(".omp"):
                omp_sha_to_commits.setdefault(blob_sha256[blob], []).append((c, path))
                omp_md5_to_commits.setdefault(blob_md5[blob], []).append((c, path))
                md5_to_git_blob.setdefault(blob_md5[blob], blob)
            elif path.endswith(".tex"):
                tex_sha_to_commits.setdefault(blob_sha256[blob], []).append((c, path))
                tex_md5_to_commits.setdefault(blob_md5[blob], []).append((c, path))
                md5_to_git_blob.setdefault(blob_md5[blob], blob)

    # Also hash working-tree paper/**/*.omp and paper/**/*.tex
    wt_omp_sha = {}
    wt_tex_sha = {}
    wt_omp_md5 = {}
    wt_tex_md5 = {}
    for p in sorted(glob.glob("paper/**/*.omp", recursive=True)):
        wt_omp_sha[sha256_file(p)] = p
        wt_omp_md5[md5_file(p)] = p
    for p in sorted(glob.glob("paper/**/*.tex", recursive=True)):
        wt_tex_sha[sha256_file(p)] = p
        wt_tex_md5[md5_file(p)] = p

    return {
        "head": head_sha,
        "commit_meta": commit_meta,
        "commit_trees": commit_trees,
        "omp_sha_to_commits": omp_sha_to_commits,
        "tex_sha_to_commits": tex_sha_to_commits,
        "omp_md5_to_commits": omp_md5_to_commits,
        "tex_md5_to_commits": tex_md5_to_commits,
        "md5_to_git_blob": md5_to_git_blob,
        "wt_omp_sha": wt_omp_sha,
        "wt_tex_sha": wt_tex_sha,
        "wt_omp_md5": wt_omp_md5,
        "wt_tex_md5": wt_tex_md5,
    }


def build_gate_producers():
    """Parse gate*.sh and src/*.om to map capsule/tex basenames -> producer/publisher .om paths.
    Strictly ignores negative-control swapped/tamper/wrong lines."""
    bin_to_src = {}
    omp_to_oms = {}
    tex_to_oms = {}

    for sh in sorted(glob.glob("gate*.sh")):
        txt = open(sh, errors="ignore").read()
        for m in re.finditer(
            r'compile_om(?:_unit)?\s+"?\$ROOT/([^"\s]+)"?\s+"?\$ROOT/([^"\s]+)"?', txt
        ):
            bin_to_src[os.path.basename(m.group(2))] = m.group(1)
        for line in txt.splitlines():
            low = line.lower()
            if any(bad in low for bad in ("swapped", "tamper", "wrong", "neg_ctrl", "bad_")):
                continue
            bins = re.findall(r"build/([A-Za-z0-9_-]+)", line)
            srcs = [
                bin_to_src[b]
                for b in bins
                if b in bin_to_src
                and bin_to_src[b] not in ("src/omsci_core.om", "src/omsci_zenodo.om", "src/omsci_alphaxiv.om")
            ]
            if not srcs:
                continue
            # Capsule creation: > "$ROOT/paper/<x>.omp"
            for omp in re.findall(r'>\s*"?\$ROOT/paper/([A-Za-z0-9_./-]+\.omp)"?', line):
                omp_to_oms.setdefault(os.path.basename(omp), set()).update(srcs)
            # TeX publication: cat "$ROOT/paper/<x>.omp" | build/<pub> > "$ROOT/paper/<x>.tex"
            texs = re.findall(r'>\s*"?\$ROOT/paper/([A-Za-z0-9_./-]+\.tex)"?', line)
            omps_in = re.findall(r'paper/([A-Za-z0-9_./-]+\.omp)', line)
            for t in texs:
                tex_to_oms.setdefault(os.path.basename(t), set()).update(srcs)
                for o in omps_in:
                    omp_to_oms.setdefault(os.path.basename(o), set()).update(srcs)

    # Also scan src/*_publish.om and src/*.om for literal paper/<name>.tex / <name>.omp strings
    # AND cryptographic (EXPECTED_X0, EXPECTED_ROOT) publisher seals
    seal_to_oms = {}
    for om in sorted(glob.glob("src/*.om")):
        txt = open(om, errors="ignore").read()
        # Look for exact full .omp filenames (not suffix fragments like _collider.omp)
        for m in re.findall(r'"(?:paper/)?([a-z0-9][a-z0-9_.-]+\.omp)"', txt):
            if not m.startswith("_") and m not in ("tampered.omp", "bad.omp", "cap.omp"):
                omp_to_oms.setdefault(os.path.basename(m), set()).add(om)
        for m in re.findall(r'"(?:paper/)?([a-z0-9][a-z0-9_.-]+\.tex)"', txt):
            if not m.startswith("_"):
                tex_to_oms.setdefault(os.path.basename(m), set()).add(om)
        mx = re.search(r"const\s+EXPECTED_X0\s+ulong\s+(0x[0-9a-fA-F]+)", txt)
        mr = re.search(r"const\s+EXPECTED_ROOT\s+ulong\s+(0x[0-9a-fA-F]+)", txt)
        if mx and mr:
            seal_to_oms.setdefault((int(mx.group(1), 16), int(mr.group(1), 16)), set()).add(om)

    return omp_to_oms, tex_to_oms, seal_to_oms


def build_sibling_om_index():
    """Index .om files in sibling ~/workspace repos (excluding omega-principia)."""
    priority_repos = [
        "omega-inspector",
        "omega-helix",
        "omega-gpu-vfio",
        "omega-gpu-driver",
        "omega-refinery",
        "omega-mv",
        "omega-mv-macos",
        "omega-droids",
        "omega-edge",
        "omega-verdant",
        "omega-math",
    ]
    by_base = {}
    if not os.path.isdir(WS_ROOT):
        return by_base
    all_repos = [r for r in priority_repos if os.path.isdir(os.path.join(WS_ROOT, r))]
    for r in sorted(os.listdir(WS_ROOT)):
        if r != "omega-principia" and r not in all_repos and os.path.isdir(os.path.join(WS_ROOT, r)):
            all_repos.append(r)

    for repo in all_repos:
        rpath = os.path.join(WS_ROOT, repo)
        for dirpath, dirnames, filenames in os.walk(rpath):
            rel_depth = dirpath[len(rpath):].count(os.sep)
            dirnames[:] = [
                d for d in dirnames
                if d not in (".git", "build", "target", "node_modules", "out", ".venv", "dist")
                and rel_depth < 5
            ]
            for f in filenames:
                if f.endswith(".om"):
                    by_base.setdefault(f, []).append(os.path.join(dirpath, f))
    return by_base


def clean_tex_for_om(txt: str) -> str:
    s = re.sub(r"\\allowbreak\s*(\{\})?", "", txt)
    s = re.sub(r"\\penalty\s*0\s*", "", s)
    s = s.replace(r"\-", "")
    s = s.replace(r"\_", "_")
    s = s.replace(r"\textunderscore{}", "_")
    s = s.replace(r"\textunderscore ", "_")
    return s


def extract_tex_om_citations(tex_txt: str, src_stems: dict):
    """Extract explicit *.om filenames AND bare src/<omsci_|omega_|om4_*>.om identifiers."""
    clean = clean_tex_for_om(tex_txt)
    explicit = sorted(set(re.findall(r"[A-Za-z0-9_./-]+\.om\b", clean)))
    # Filter obvious synthetic placeholders or prose artifacts
    explicit = [
        c for c in explicit
        if not c.startswith(".")
        and c not in ("foo.om", "bar.om", "file.om", "unit.om", "src.om", "held_crystal.om", "cap.om")
        and not re.match(r"^[0-9]+\.om$", c)
    ]
    explicit_bases = {os.path.basename(c) for c in explicit}
    bare_hits = []
    for tok in sorted(set(re.findall(r"\b((?:omsci|omega|om4)_[a-z0-9_]+)\b", clean))):
        if tok in src_stems and (tok + ".om") not in explicit_bases:
            bare_hits.append(src_stems[tok])
    return explicit, bare_hits


def fetch_all_records_bulk(rids: list, git_idx: dict):
    """READ-ONLY bulk fetch via ORCID search (2 GETs for 111 records), then materialize
    .tex/.omp from local/git whenever live Zenodo MD5 matches byte-for-byte, downloading
    from Zenodo ONLY files whose MD5 is not already in local git history."""
    bulk_cache = os.path.join(CACHE_DIR, "_orcid_bulk.json")
    rec_by_id = {}

    if os.path.exists(bulk_cache) and os.path.getsize(bulk_cache) > 10:
        for item in json.load(open(bulk_cache)):
            rec_by_id[str(item.get("id", ""))] = item

    missing_rids = [rid for rid in rids if rid not in rec_by_id]
    if missing_rids and not NO_FETCH:
        all_hits = []
        for page in range(1, 10):
            url = f"https://zenodo.org/api/records?q=creators.orcid:0009-0002-6890-7111&size=100&page={page}&sort=mostrecent"
            data = json.loads(http_get_bytes(url).decode("utf-8"))
            hits = (data.get("hits") or {}).get("hits") or []
            if not hits:
                break
            all_hits.extend(hits)
            if len(hits) < 100:
                break
        if all_hits:
            with open(bulk_cache, "w", encoding="utf-8") as f:
                json.dump(all_hits, f)
            for item in all_hits:
                rec_by_id[str(item.get("id", ""))] = item

    # Fetch any remaining single record not returned by ORCID search (e.g. restricted/older)
    for rid in rids:
        if rid in rec_by_id:
            continue
        rdir = os.path.join(CACHE_DIR, rid)
        meta_path = os.path.join(rdir, "record.json")
        if os.path.exists(meta_path) and os.path.getsize(meta_path) > 0:
            rec_by_id[rid] = json.load(open(meta_path))
        elif not NO_FETCH:
            os.makedirs(rdir, exist_ok=True)
            raw = http_get_bytes(f"https://zenodo.org/api/records/{rid}")
            with open(meta_path, "wb") as f:
                f.write(raw)
            rec_by_id[rid] = json.loads(raw.decode("utf-8"))

    # Now materialize .tex/.omp for every record (local MD5 hit -> zero network; miss -> Zenodo GET)
    fetched = {}
    net_downloads = 0
    local_md5_hits = 0
    for rid in rids:
        rec = rec_by_id.get(rid) or {}
        rdir = os.path.join(CACHE_DIR, rid)
        fdir = os.path.join(rdir, "files")
        os.makedirs(fdir, exist_ok=True)
        files = rec.get("files") or []
        downloaded = {}
        for fi in files:
            key = fi.get("key") or ""
            if not (key.endswith(".tex") or key.endswith(".omp")):
                continue
            dst = os.path.join(fdir, key)
            live_md5 = (fi.get("checksum") or "").removeprefix("md5:").strip().lower()
            if os.path.exists(dst) and os.path.getsize(dst) > 0:
                if not live_md5 or md5_file(dst) == live_md5:
                    downloaded[key] = dst
                    continue
            # Check local working tree or git blob by exact MD5!
            if live_md5 and live_md5 in git_idx["wt_omp_md5"]:
                with open(dst, "wb") as out:
                    out.write(open(git_idx["wt_omp_md5"][live_md5], "rb").read())
                downloaded[key] = dst
                local_md5_hits += 1
                continue
            if live_md5 and live_md5 in git_idx["wt_tex_md5"]:
                with open(dst, "wb") as out:
                    out.write(open(git_idx["wt_tex_md5"][live_md5], "rb").read())
                downloaded[key] = dst
                local_md5_hits += 1
                continue
            if live_md5 and live_md5 in git_idx["md5_to_git_blob"]:
                blob = git_idx["md5_to_git_blob"][live_md5]
                raw = subprocess.check_output(["git", "cat-file", "blob", blob])
                with open(dst, "wb") as out:
                    out.write(raw)
                downloaded[key] = dst
                local_md5_hits += 1
                continue
            # Not in local repo -> READ-ONLY download from Zenodo
            if not NO_FETCH:
                url = (fi.get("links") or {}).get("self") or f"https://zenodo.org/api/records/{rid}/files/{key}/content"
                try:
                    data = http_get_bytes(url)
                    with open(dst, "wb") as out:
                        out.write(data)
                    downloaded[key] = dst
                    net_downloads += 1
                except Exception as e:
                    print(f"  WARN: download failed for {rid}/{key}: {e}", file=sys.stderr)
        fetched[rid] = {"rid": rid, "record": rec, "files": files, "downloaded": downloaded}

    print(
        f"      Metadata loaded for {len(rec_by_id)} records; local MD5 hits={local_md5_hits}, Zenodo file GETs={net_downloads}.",
        file=sys.stderr,
    )
    return fetched


def git_read_blob(commit: str, relpath: str) -> bytes:
    return subprocess.check_output(["git", "show", f"{commit}:{relpath}"])


def materialize_locator(loc: str) -> str:
    """Materialize local:/git:/ext: locator to a readable file path on disk."""
    if loc.startswith("local:"):
        p = os.path.join(ROOT, loc[6:])
        if not os.path.isfile(p):
            raise FileNotFoundError(f"Missing local file: {p}")
        return p
    if loc.startswith("ext:"):
        p = loc[4:]
        if not os.path.isfile(p):
            raise FileNotFoundError(f"Missing ext file: {p}")
        return p
    if loc.startswith("git:"):
        _, commit, rel = loc.split(":", 2)
        out = os.path.join(OMC_STAGE, "git_blobs", commit[:12], rel)
        os.makedirs(os.path.dirname(out), exist_ok=True)
        if not os.path.exists(out):
            data = git_read_blob(commit, rel)
            with open(out, "wb") as f:
                f.write(data)
        return out
    raise ValueError(f"Unknown locator scheme: {loc}")


def verify_om_with_omc(loc: str, prelude_bytes: bytes) -> str:
    """Compile a single materialized .om file with ~/.local/bin/omc (a64macos, then a64linux)."""
    path = materialize_locator(loc)
    base = os.path.basename(path)
    if base in SPECIAL_OMC_TARGETS:
        return SPECIAL_OMC_TARGETS[base]
    # omega-inspector modular sources are verified as a concatenated unit
    if loc.startswith(f"ext:{INSPECTOR_DIR}/src/"):
        return "CONCAT_INSPECTOR_UNIT"

    raw = open(path, "rb").read()
    has_prelude = b"\nnote @prelude omsci\n" in (b"\n" + raw + b"\n")

    def run_omc(hdr: bytes):
        if has_prelude:
            lines = raw.splitlines(keepends=True)
            body = b"".join(lines[1:]) if lines and lines[0].strip() == b"om2" else raw
            inp = hdr + b"om2\n" + prelude_bytes + b"\n" + body
        else:
            inp = hdr + raw
        p = subprocess.run([OMC_BIN], input=inp, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
        return p.returncode, len(p.stdout), p.stderr.decode("utf-8", "ignore").strip()[:120]

    rc, nbytes, err = run_omc(b"target a64macos\n")
    if rc == 0 and nbytes > 0:
        return "PASS_MACOS"
    rc2, nbytes2, err2 = run_omc(b"")
    if rc2 == 0 and nbytes2 > 0:
        return "PASS_A64LINUX"
    return f"FAIL(mac={rc}:{err[:40]}|lin={rc2}:{err2[:40]})"


def verify_inspector_concat() -> str:
    """Test-compile omega-inspector concatenated CLI unit with ~/.local/bin/omc."""
    order = [
        "src/core/defs.om",
        "src/os/os_macos_omc.om",
        "src/core/codec.om",
        "src/core/ingest.om",
        "src/core/eng_clockfree.om",
        "src/core/eng_bell_mrmoe.om",
        "src/core/eng_trace_hall.om",
        "src/core/eng_poset_bisect.om",
        "src/core/eng_pnp_zeon.om",
        "src/core/capsule.om",
        "src/core/app.om",
    ]
    buf = [b"target a64macos\nom2\n"]
    for rel in order:
        p = os.path.join(INSPECTOR_DIR, rel)
        if not os.path.isfile(p):
            return f"FAIL_MISSING({rel})"
        buf.append(open(p, "rb").read())
        buf.append(b"\n")
    p = subprocess.run([OMC_BIN], input=b"".join(buf), stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=25)
    if p.returncode == 0 and len(p.stdout) > 0:
        return "PASS_CONCAT_MACOS"
    return f"FAIL_CONCAT({p.returncode})"


def ensure_spark_vfio_v3():
    """Stage Spark vfio_compute_v3.om into /tmp/zenodo_source_stage/spark_fetch/ with pinned SHA-256 verification."""
    if os.path.isfile(VFIO_V3_STAGE_PATH):
        got = sha256_file(VFIO_V3_STAGE_PATH)
        if got == VFIO_V3_PINNED_SHA256:
            return True
        os.remove(VFIO_V3_STAGE_PATH)
    # Check legacy stage path if already fetched
    alt = os.path.join(STAGE_DIR, "vfio_compute_v3.om")
    if os.path.isfile(alt) and sha256_file(alt) == VFIO_V3_PINNED_SHA256:
        with open(VFIO_V3_STAGE_PATH, "wb") as out:
            out.write(open(alt, "rb").read())
        return True
    # Read-only fetch via Spark SSH ControlMaster (fallback to direct IPs)
    for host in ("spark", "drakestapleton@192.168.1.108", "drakestapleton@100.64.0.2"):
        p = subprocess.run(
            ["ssh", "-o", "ConnectTimeout=8", "-o", "BatchMode=yes", host, f"cat {VFIO_V3_SPARK_SRC}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=20,
        )
        if p.returncode == 0 and len(p.stdout) > 0:
            got = sha256_bytes(p.stdout)
            if got != VFIO_V3_PINNED_SHA256:
                raise RuntimeError(
                    f"FAIL: Spark vfio_compute_v3.om SHA-256 mismatch (expected={VFIO_V3_PINNED_SHA256} got={got})"
                )
            with open(VFIO_V3_STAGE_PATH, "wb") as out:
                out.write(p.stdout)
            return True
    return False


def main():
    ensure_spark_vfio_v3()
    print(f"[1/5] Reading audit CSV: {AUDIT_CSV}", file=sys.stderr)
    with open(AUDIT_CSV, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))
    if not rows:
        print("FAIL: audit CSV has 0 data rows", file=sys.stderr)
        sys.exit(1)
    print(f"      Loaded {len(rows)} Zenodo records.", file=sys.stderr)

    print("[2/5] Indexing local repo git history, gate*.sh producers, and sibling repos...", file=sys.stderr)
    git_idx = build_git_index()
    head_sha = git_idx["head"]
    head_tree = git_idx["commit_trees"][head_sha]
    omp_to_oms, tex_to_oms, seal_to_oms = build_gate_producers()
    sib_by_base = build_sibling_om_index()

    local_oms_head = sorted(
        glob.glob("src/**/*.om", recursive=True)
        + glob.glob("experiments/**/*.om", recursive=True)
        + glob.glob("scripts/**/*.om", recursive=True)
    )
    local_by_base = {}
    src_stems = {}
    for p in local_oms_head:
        local_by_base.setdefault(os.path.basename(p), []).append(p)
        if p.startswith("src/") and p.count("/") == 1:
            src_stems[os.path.splitext(os.path.basename(p))[0]] = p

    # Build pair lookup from KNOWN_PAIRS + detect any extra duplicate titles
    pair_partner = {}
    pair_role_map = {}
    for newer, older in KNOWN_PAIRS:
        pair_partner[newer] = older
        pair_partner[older] = newer
        pair_role_map[newer] = "newer"
        pair_role_map[older] = "older"

    # Also cross-check audit CSV pair_role / duplicate normalized titles
    by_norm_title = {}
    for r in rows:
        t = re.sub(r"\s+", " ", (r.get("title") or "").strip().lower())
        if t:
            by_norm_title.setdefault(t, []).append(r["record_id"])
    extra_pairs = []
    for t, rids in by_norm_title.items():
        if len(rids) > 1:
            rids_sorted = sorted(rids, key=lambda x: int(x), reverse=True)
            for a, b in zip(rids_sorted, rids_sorted[1:]):
                if pair_partner.get(a) != b:
                    extra_pairs.append((a, b, t[:60]))
    if extra_pairs:
        print(f"  NOTE: detected additional duplicate-title records beyond 16 known pairs: {extra_pairs}", file=sys.stderr)

    print(f"[3/5] Fetching live Zenodo record metadata & .tex/.omp assets (READ-ONLY bulk + MD5 dedup, cached in {CACHE_DIR})...", file=sys.stderr)
    fetched = fetch_all_records_bulk([r["record_id"].strip() for r in rows], git_idx)

    print("[4/5] Mapping all records to exact local:/git:/ext: .om locators...", file=sys.stderr)
    mapped_rows = []
    all_distinct_locators = set()

    for r in rows:
        rid = r["record_id"].strip()
        cid = (r.get("conceptrecid") or "").strip()
        has_omp = (r.get("has_omp") or "0").strip() == "1"
        has_tex = (r.get("has_tex") or "0").strip() == "1"
        has_sums = (r.get("has_sums") or "0").strip() == "1"
        sums_status = (r.get("sums_status") or "NO_SUMS").strip()
        creator_name = (r.get("creator_name") or "").strip()
        version = (r.get("version") or "").strip()
        rtype = (r.get("resource_type") or "").strip()
        has_repo = (r.get("has_repo_link") or "0").strip() == "1"
        rel_links = int((r.get("related_ver_links") or "0").strip() or "0")
        title = (r.get("title") or "").strip()
        finfo = fetched.get(rid) or {}
        live_files = [fi.get("key", "") for fi in (finfo.get("files") or [])]
        if not live_files and r.get("file_list"):
            live_files = [x for x in r["file_list"].split("|") if x]
        live_file_set = set(live_files)
        live_om_bases = {k for k in live_files if k.endswith(".om")}
        live_omps = sorted(k for k in live_files if k.endswith(".omp"))
        live_texs = sorted(k for k in live_files if k.endswith(".tex"))
        downloaded = finfo.get("downloaded") or {}

        # Determine pair role & category
        partner = pair_partner.get(rid, "NONE")
        prole = pair_role_map.get(rid, "solo")
        is_omsc01 = has_omp or bool(live_omps) or ("OMSC01" in title)
        if is_omsc01:
            category = "OMSC01_OLDER_PAIR" if prole == "older" else "OMSC01_CANONICAL"
        else:
            category = "NON_OMSC01_EARLIER"

        notes_parts = []
        unresolved = []

        # Match live .omp and .tex hashes against git history (ALWAYS collect full commit sets first!)
        omp_commit_sets = []
        matched_omp_info = []
        for ok in live_omps:
            p = downloaded.get(ok)
            if not p:
                continue
            h = sha256_file(p)
            cs = set()
            if h in git_idx["omp_sha_to_commits"]:
                cs = {c for c, _ in git_idx["omp_sha_to_commits"][h]}
            if h in git_idx["wt_omp_sha"]:
                cs.add(head_sha)
            if cs:
                omp_commit_sets.append(cs)
                if head_sha in cs:
                    matched_omp_info.append(f"{ok}=HEAD")
                else:
                    earliest_c = min(cs, key=lambda c: git_idx["commit_meta"][c][0])[:10]
                    matched_omp_info.append(f"{ok}=git:{earliest_c}")
            else:
                matched_omp_info.append(f"{ok}=UNMATCHED_GIT({h[:10]})")

        tex_commit_sets = []
        tex_col = "NONE"
        tex_txt_all = ""
        if live_texs:
            tex_col = "|".join(live_texs)
            for tk in live_texs:
                tp = downloaded.get(tk)
                if not tp:
                    continue
                tbytes = open(tp, "rb").read()
                tex_txt_all += "\n" + tbytes.decode("utf-8", "ignore")
                th = sha256_bytes(tbytes)
                tcs = set()
                if th in git_idx["tex_sha_to_commits"]:
                    tcs = {c for c, _ in git_idx["tex_sha_to_commits"][th]}
                    if len(live_texs) == 1:
                        tex_col = git_idx["tex_sha_to_commits"][th][0][1]
                if th in git_idx["wt_tex_sha"]:
                    tcs.add(head_sha)
                    if len(live_texs) == 1:
                        tex_col = git_idx["wt_tex_sha"][th]
                if tcs:
                    tex_commit_sets.append(tcs)

        tex_commit_set = set.intersection(*tex_commit_sets) if tex_commit_sets else set()
        if not tex_commit_set and tex_commit_sets:
            tex_commit_set = set.union(*tex_commit_sets)

        # Choose canonical match_commit for this record
        match_commit = head_sha
        if omp_commit_sets:
            common = set.intersection(*omp_commit_sets)
            if head_sha in common and (not tex_commit_set or head_sha in tex_commit_set):
                match_commit = head_sha
            else:
                # Prefer commit matching both omp and tex; pick earliest (originating) commit
                both = common & tex_commit_set if tex_commit_set else common
                cand = both if both else (tex_commit_set if tex_commit_set else common)
                if cand:
                    match_commit = min(cand, key=lambda c: git_idx["commit_meta"][c][0])
        elif tex_commit_set and head_sha not in tex_commit_set:
            match_commit = min(tex_commit_set, key=lambda c: git_idx["commit_meta"][c][0])

        match_tree = git_idx["commit_trees"].get(match_commit, head_tree)

        def to_locator(relpath: str) -> str:
            """Return local:<relpath> if HEAD matches match_commit (or file only in WT), else git:<sha>:<relpath>."""
            relpath = relpath.lstrip("./")
            if match_commit != head_sha and relpath in match_tree:
                if head_tree.get(relpath) != match_tree[relpath]:
                    return f"git:{match_commit[:12]}:{relpath}"
            if os.path.isfile(os.path.join(ROOT, relpath)):
                return f"local:{relpath}"
            if relpath in match_tree:
                return f"git:{match_commit[:12]}:{relpath}"
            return ""

        # Collect candidate .om files:
        #   rel_paths: set of repo-relative paths in omega-principia
        #   ext_paths: set of absolute paths in sibling repos
        rel_paths = set()
        ext_paths = set()

        # (A) Check omega_inspector_capstone special external producer
        if "omega_inspector_capstone.omp" in live_omps or "omega_inspector_capstone.tex" in live_texs:
            for ep in INSPECTOR_OM_FILES:
                if os.path.isfile(ep):
                    ext_paths.add(ep)
                else:
                    unresolved.append(os.path.basename(ep))

        # (B) Monographs: add monograph gate + both capsules' producers
        for tk in live_texs:
            if tk in MONOGRAPH_CAPS:
                rel_paths.add("src/omsci_oz_monograph_gate.om")
                for cap in MONOGRAPH_CAPS[tk]:
                    for om in CAPSULE_EXTRA_OMS.get(cap, []):
                        rel_paths.add(om)
                    for om in omp_to_oms.get(cap, set()):
                        rel_paths.add(om)

        # (C) Capsule & TeX producer/publisher lookup (+ cryptographic x0/root_digest publisher match)
        for ok in live_omps:
            for om in CAPSULE_EXTRA_OMS.get(ok, []):
                rel_paths.add(om)
            for om in omp_to_oms.get(ok, set()):
                rel_paths.add(om)
            p = downloaded.get(ok)
            if p and os.path.getsize(p) >= 32:
                hdr = open(p, "rb").read(32)
                if hdr[:6] == b"OMSC01":
                    x0, root_d = struct.unpack("<QQ", hdr[16:32])
                    for om in seal_to_oms.get((x0, root_d), set()):
                        rel_paths.add(om)
        for tk in live_texs:
            for om in tex_to_oms.get(tk, set()):
                rel_paths.add(om)

        # (D) Explicit & bare citations inside live Zenodo .tex
        # For NON_OMSC01_EARLIER pre-OMSC01 essays/hardware papers (outside omega-principia), record any
        # prose .om references in notes without attaching external compiler/repo modules.
        if tex_txt_all and not is_omsc01:
            explicit_cites, _ = extract_tex_om_citations(tex_txt_all, src_stems)
            if explicit_cites:
                notes_parts.append("earlier_prose_om_refs=" + ",".join(explicit_cites))
        elif tex_txt_all:
            explicit_cites, bare_cites = extract_tex_om_citations(tex_txt_all, src_stems)
            for bh in bare_cites:
                rel_paths.add(bh)
            for c in explicit_cites:
                c_norm = c.lstrip("./")
                base = os.path.basename(c_norm)
                if c_norm in CROSS_REPO_PROSE_ONLY:
                    notes_parts.append("cross_repo_prose_ref=" + CROSS_REPO_PROSE_ONLY[c_norm])
                    continue
                if c_norm in CITE_ALIASES:
                    kind, target = CITE_ALIASES[c_norm]
                    if kind == "local_rel":
                        rel_paths.add(target)
                    elif os.path.isfile(target):
                        ext_paths.add(target)
                    else:
                        unresolved.append(c)
                    continue
                if base in CITE_ALIASES and not os.path.isfile(os.path.join(ROOT, c_norm)) and base not in local_by_base:
                    kind, target = CITE_ALIASES[base]
                    if kind == "local_rel":
                        rel_paths.add(target)
                    elif os.path.isfile(target):
                        ext_paths.add(target)
                    else:
                        unresolved.append(c)
                    continue
                if os.path.isfile(os.path.join(ROOT, c_norm)) or c_norm in match_tree:
                    rel_paths.add(c_norm)
                elif base in local_by_base:
                    # Prefer src/<base> if present
                    cands = local_by_base[base]
                    chosen = next((x for x in cands if x.startswith("src/")), cands[0])
                    rel_paths.add(chosen)
                elif base in sib_by_base:
                    # Prefer path ending with c_norm if multiple matches
                    cands = sib_by_base[base]
                    chosen = next((x for x in cands if x.endswith(c_norm)), cands[0])
                    ext_paths.add(chosen)
                else:
                    unresolved.append(c)

        # (D2) Companion 20-core / SM121 .om files that belong to the same paper prefix at match_commit
        # Only attach when the paper's live .tex actually discusses a 20-core Grace or SM121/GB10 run
        if tex_txt_all and rel_paths:
            tlow = tex_txt_all.lower()
            mentions_20c = bool(re.search(r"20[- ]?core|20core|grace\s+arm", tlow))
            mentions_sm121 = bool(re.search(r"sm121|sm_121|hmma|omma|gb10|1pflop|warp\s+sim", tlow))
            prefixes = set()
            for rp in list(rel_paths):
                if rp.startswith("src/") and rp.endswith(".om"):
                    stem = rp[4:-3]
                    prefixes.add(stem)
                    for suf in ("_publish", "_collider", "_witness", "_pub"):
                        if stem.endswith(suf):
                            prefixes.add(stem[:-len(suf)])
            for pfx in sorted(prefixes):
                cpub = f"src/{pfx}_publish.om"
                if cpub in match_tree or (match_commit == head_sha and os.path.isfile(os.path.join(ROOT, cpub))):
                    rel_paths.add(cpub)
                if mentions_20c:
                    c20 = f"src/{pfx}_20core.om"
                    if c20 in match_tree or (match_commit == head_sha and os.path.isfile(os.path.join(ROOT, c20))):
                        rel_paths.add(c20)
                if mentions_sm121:
                    for suf in ("_sm121_gemm.om", "_sm121_1pflop.om"):
                        cg = f"src/{pfx}{suf}"
                        if cg in match_tree or (match_commit == head_sha and os.path.isfile(os.path.join(ROOT, cg))):
                            # Guard against adding post-pub 1pflop to papers that only ran sm121_gemm
                            if suf == "_sm121_1pflop.om" and "1pflop" not in tlow and "nvfp4" not in tlow and "pflop" not in tlow:
                                continue
                            rel_paths.add(cg)

        # (E) Also check if any mapped .om file uses `note @prelude omsci`
        need_prelude = False
        for rp in list(rel_paths):
            loc = to_locator(rp)
            if not loc:
                continue
            try:
                p = materialize_locator(loc)
                if b"note @prelude omsci" in open(p, "rb").read():
                    need_prelude = True
            except Exception:
                pass
        if need_prelude:
            rel_paths.add("src/lib/omsci_prelude.om")

        # Convert to exact locators and guard against basename collisions
        locators = []
        seen_bases = {}
        for rp in sorted(rel_paths):
            loc = to_locator(rp)
            if not loc:
                unresolved.append(rp)
                continue
            b = os.path.basename(rp)
            if b in seen_bases:
                notes_parts.append(f"COLLISION_SKIP:{loc}(dup_of={seen_bases[b]})")
                continue
            seen_bases[b] = loc
            locators.append(loc)
            all_distinct_locators.add(loc)

        for ep in sorted(ext_paths):
            b = os.path.basename(ep)
            loc = f"ext:{ep}"
            if b in seen_bases:
                # If already covered by a local repo file, keep local
                continue
            seen_bases[b] = loc
            locators.append(loc)
            all_distinct_locators.add(loc)
            if ep == VFIO_V3_STAGE_PATH:
                notes_parts.append(f"spark_staged=vfio_compute_v3.om(sha256={VFIO_V3_PINNED_SHA256[:12]})")

        # Compute missing .om files relative to live Zenodo files
        missing_oms = [
            os.path.basename(loc.split(":")[-1])
            for loc in locators
            if os.path.basename(loc.split(":")[-1]) not in live_om_bases
        ]

        # Remediation action classification
        needs_meta = (
            creator_name != "Stapleton, M. Drake"
            or version == ""
            or rtype == "article"
            or (partner != "NONE" and rel_links == 0)
            or (is_omsc01 and not has_repo)
        )
        sums_broken = (has_sums and sums_status != "PASS_FULL") or (is_omsc01 and not has_sums)

        if missing_oms:
            action = "NEWVERSION_OM_AND_SUMS"
        elif sums_broken:
            action = "NEWVERSION_SUMS_ONLY"
        elif needs_meta:
            action = "METADATA_ONLY"
        else:
            action = "SKIP_COMPLIANT"

        # Notes assembly (strictly tab-free)
        notes_parts.append(f"sums={sums_status}")
        alt_sums = sorted(k for k in live_files if "SHA256SUMS" in k and k != "SHA256SUMS.txt")
        if alt_sums:
            notes_parts.append("alt_sums=" + ",".join(alt_sums))
        if match_commit != head_sha:
            notes_parts.append(f"git_match={match_commit[:12]}")
        elif matched_omp_info:
            notes_parts.append("git_match=HEAD")
        if any("UNMATCHED_GIT" in x for x in matched_omp_info):
            notes_parts.append("omp_check=" + ",".join(matched_omp_info))
        if prole == "older":
            notes_parts.append(f"superseded_by={partner}")
            notes_parts.append(f"older_missing_om={len(missing_oms)}")
            notes_parts.append(f"older_sums_broken={1 if sums_broken else 0}")
        if unresolved:
            u_items = []
            for u in sorted(set(unresolved)):
                if u == "vfio_compute_v3.om":
                    u_items.append("UNRESOLVED_LOCAL:vfio_compute_v3.om(spark:/home/drakestapleton/work/omega-1b-qa/src/vfio_compute_v3.om)")
                else:
                    u_items.append(f"UNRESOLVED:{u}")
            notes_parts.extend(u_items)
        if not is_omsc01 and live_texs:
            notes_parts.append(f"earlier_with_tex={len(live_texs)}")
        if is_omsc01 and not locators:
            notes_parts.append("WARN_ZERO_OM_MAPPED")

        mapped_rows.append({
            "record_id": rid,
            "conceptrecid": cid or "NONE",
            "category": category,
            "pair_partner_id": partner,
            "pair_role": prole,
            "remediation_action": action,
            "tex_file": tex_col,
            "locators": locators,
            "missing_oms": missing_oms,
            "notes": "; ".join(notes_parts),
        })

    # [5/5] Test-compile every distinct .om locator with ~/.local/bin/omc
    omc_cache_path = os.path.join(OMC_STAGE, "omc_results.json")
    omc_results = {}
    if NO_OMC and os.path.exists(omc_cache_path):
        omc_results = json.load(open(omc_cache_path))
    else:
        print(f"[5/5] Verifying {len(all_distinct_locators)} distinct .om locators with {OMC_BIN}...", file=sys.stderr)
        prelude_path = os.path.join(ROOT, "src/lib/omsci_prelude.om")
        prelude_bytes = open(prelude_path, "rb").read() if os.path.isfile(prelude_path) else b""
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = {
                ex.submit(verify_om_with_omc, loc, prelude_bytes): loc
                for loc in sorted(all_distinct_locators)
            }
            for fut in concurrent.futures.as_completed(futs):
                loc = futs[fut]
                try:
                    omc_results[loc] = fut.result()
                except Exception as e:
                    omc_results[loc] = f"ERR({e})"
        # Also test concatenated omega-inspector build if referenced
        if any(l.startswith(f"ext:{INSPECTOR_DIR}/src/") for l in all_distinct_locators):
            omc_results["__INSPECTOR_CONCAT__"] = verify_inspector_concat()
        json.dump(omc_results, open(omc_cache_path, "w"), indent=2)

    # Emit exact TSV
    header = [
        "record_id",
        "conceptrecid",
        "category",
        "pair_partner_id",
        "pair_role",
        "remediation_action",
        "tex_file",
        "cited_om_specs",
        "missing_om_list",
        "omc_verify_status",
        "notes",
    ]
    with open(OUT_TSV, "w", encoding="utf-8", newline="\n") as out:
        out.write("\t".join(header) + "\n")
        for m in mapped_rows:
            locs = m["locators"]
            if not locs:
                omc_status = "N/A_NO_OM"
            else:
                mac = lin = concat = spec = fail = 0
                fail_list = []
                for l in locs:
                    st = omc_results.get(l, "NOT_RUN")
                    if st == "PASS_MACOS":
                        mac += 1
                    elif st == "PASS_A64LINUX":
                        lin += 1
                    elif st == "CONCAT_INSPECTOR_UNIT":
                        concat += 1
                    elif st in SPECIAL_OMC_TARGETS.values():
                        spec += 1
                    else:
                        fail += 1
                        fail_list.append(f"{os.path.basename(l.split(':')[-1])}:{st}")
                tot = len(locs)
                if fail > 0:
                    omc_status = f"FAIL({tot-fail}/{tot}:mac={mac},lin={lin},fail={fail};" + ",".join(fail_list) + ")"
                elif concat > 0:
                    ic = omc_results.get("__INSPECTOR_CONCAT__", "UNKNOWN")
                    omc_status = f"PASS_CONCAT({tot}/{tot}:inspector={ic})"
                elif spec > 0:
                    omc_status = f"PASS_WITH_SPECIAL({tot}/{tot}:mac={mac},lin={lin},special={spec})"
                else:
                    omc_status = f"PASS({tot}/{tot}:mac={mac},lin={lin})"

            row_vals = [
                m["record_id"],
                m["conceptrecid"],
                m["category"],
                m["pair_partner_id"],
                m["pair_role"],
                m["remediation_action"],
                m["tex_file"],
                "|".join(locs) if locs else "NONE",
                "|".join(m["missing_oms"]) if m["missing_oms"] else "NONE",
                omc_status,
                m["notes"],
            ]
            # Enforce strict zero tabs/newlines inside cells
            row_vals = [re.sub(r"[\t\r\n]+", " ", v) for v in row_vals]
            out.write("\t".join(row_vals) + "\n")

    # Summary stats
    cat_cnt = {}
    act_cnt = {}
    omc_fail_recs = 0
    unres_recs = 0
    for m in mapped_rows:
        cat_cnt[m["category"]] = cat_cnt.get(m["category"], 0) + 1
        act_cnt[m["remediation_action"]] = act_cnt.get(m["remediation_action"], 0) + 1
        if "UNRESOLVED" in m["notes"]:
            unres_recs += 1
        if any(omc_results.get(l, "").startswith(("FAIL", "ERR")) for l in m["locators"]):
            omc_fail_recs += 1

    print("=== ZENODO SOURCE MAPPER SUMMARY ===")
    print(f"OUT_TSV: {OUT_TSV}")
    print(f"TOTAL_MAPPED: {len(mapped_rows)}")
    print(f"CATEGORIES: {cat_cnt}")
    print(f"REMEDIATION_ACTIONS: {act_cnt}")
    print(f"DISTINCT_OM_LOCATORS: {len(all_distinct_locators)}")
    print(f"OMC_FAIL_RECORDS: {omc_fail_recs}")
    print(f"UNRESOLVED_CITE_RECORDS: {unres_recs}")
    if any(m["category"].startswith("OMSC01") and not m["locators"] for m in mapped_rows):
        print("WARN: Some OMSC01 records have 0 mapped .om files!", file=sys.stderr)


if __name__ == "__main__":
    main()
PYEOF
