# `omega-trace` v1.0 Principia Collider & Live Zenodo Receipt (`2026-11-29`)

- **Date:** `2026-11-29`
- **Live Zenodo DOI:** [`10.5281/zenodo.24665682`](https://zenodo.org/records/24665682) (`HTTP 200`, `paper/omega_trace.pdf` = `71 KB`, `OVERFULL_HBOX=0`)
- **alphaXiv Status:** `BLOCKED (rc=68)` — active web-session draft `01a22919-5059-7aa7-b37a-2fe0e00907d5` at `alphaxiv.org/submit` requires OAuth/web discard before MCP `publish_paper`.
- **3-Node Bit-Exact `OMSC01` Capsule (`paper/omega_trace.omp`, `672` bytes):**
  - `SHA-256 = 3086342a77d25c9e9b3e8c62cfaedcb9cb4bfdc947a87fa502f6f1c965053c2a`
  - `omh08_x0 = 0x3f56edb5d12bb7f0`, `root = 0x46c997a256a2555f`
  - Apple Silicon MacBook: `106 us` (bit-exact)
  - DGX Spark Grace ARM64: `174 us` (bit-exact)
  - Raspberry Pi 5 (`hub`): `349 us` (bit-exact)
- **Standalone CLI & Integrations:**
  - `bin/omega-trace`: `32,584` bytes static pure-`OM-2` Linux AArch64 ELF (zero C, zero `libc`), `OMEGA-TRACE SELF-TEST PASS (8/8)`
  - Integrated into **Hop** (`spark:git/hop.git` `e8eca55`, `HOP_OMEGA_TRACE_GATE: PASS`) and **Sovereign Fleet** (`omega-fleet` `05031b2`, `POST /api/v1/droids/trace-audit`).

```yaml
audit_metadata:
  schema_version: "2026-11-28"
  lean_proof:
    file: "proofs/OmegaTraceProofs.lean"
    lean_version: "4.36.0"
    theorems_total: 14
    theorems_proved: 14
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - { name: "neg_ctrl_global_shuffle_fakes_ramp_mismatch", refuted: true }
      - { name: "neg_ctrl_positional_stream_shifts_on_drop", refuted: true }
      - { name: "neg_ctrl_unguarded_pipe_accepts_empty_stream", refuted: true }
      - { name: "neg_ctrl_wait_cycle_3_violates_irreflexivity", refuted: true }
```

## Lean 4 Broken-Model Negative Controls (`negative_controls: PASS`)

- `proofs/OmegaTraceProofs.lean` (`Lean 4.36.0`, `-DwarningAsError=true`, `14 / 14` theorems, `0` incomplete proofs, `0` `native_decide`, standard core axioms `[propext, Classical.choice, Quot.sound]` / `[]` only, **`4/4` `broken_model_controls` refuted**): `neg_ctrl_global_shuffle_fakes_ramp_mismatch`, `neg_ctrl_positional_stream_shifts_on_drop`, `neg_ctrl_unguarded_pipe_accepts_empty_stream`, `neg_ctrl_wait_cycle_3_violates_irreflexivity`.
