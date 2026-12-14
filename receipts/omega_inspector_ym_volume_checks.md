---
audit_metadata:
  paper_stem: ym_volume
  audit_floor: "2026-11-28"
  checked_on: "2026-12-12"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/YangVolume.lean
  lean_verified: true
  lean_declarations: 132
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_previous, broken_model: "Premature crossing", refuted: true}
    - {name: neg_ctrl_next, broken_model: "Late crossing", refuted: true}
    - {name: neg_ctrl_zero, broken_model: "Zero denominator", refuted: true}
    - {name: neg_ctrl_constant, broken_model: "Replace affine coupling by constant", refuted: true}
    - {name: neg_ctrl_two, broken_model: "Recover cosine coefficient from two samples", refuted: true}
    - {name: neg_ctrl_log, broken_model: "Drop logarithm remainder for a large atom", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 70203b16a17869489070cb60cfa77e70f78263b5294f28ef7637f24a89eb33ca
  packet_sha256: 05209649b0ae43dabd04c35b4913177ad478c9f040f9b837dac3e40059b1a5ac
  omh08_x0: "0x7da50fca8faee0d9"
  root_digest: "0xda3af53bf31c55b1"
---

# Verification for Volume growth of the thermal partition ratio in SU(3) lattice gauge theory

The 44 Lean modules prove a lower bound on the finite-volume partition ratio. No local error bound or continuum mass gap follows. The 408 first crossings concern the explicit lower bound. The full Lean 4.32.0 build checked 132 indexed declarations. Lean 4.36.0 checked ten independent declarations including six negative controls. The raw outputs accompany the paper. The source archive and data archive replay matched the verification log exactly.

The seeded ARM64 compiler SHA-256 was `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3`. The Apple Silicon compiler SHA-256 was `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`. Both calculators matched the table and Lean source. An early threshold in mode D returned 66. Changing the row inside the sealed packet returned 108. A modified source digest returned 61. All three rejections produced empty output.

## Witness, physical Mac, Spark and Pi 5, then emulated x86 on Spark

```text
YANG01 paper=9 bytes=25527 indexed=132 counterexamples=6 sha256=05209649b0ae43dabd04c35b4913177ad478c9f040f9b837dac3e40059b1a5ac x0=0x7da50fca8faee0d9 root=0xda3af53bf31c55b1 guards=6
YANG_SERIES_PASS Darwin arm64 ym_volume 70203b16a17869489070cb60cfa77e70f78263b5294f28ef7637f24a89eb33ca
YANG_SERIES_PASS Linux aarch64 ym_volume 70203b16a17869489070cb60cfa77e70f78263b5294f28ef7637f24a89eb33ca
YANG_SERIES_PASS Linux aarch64 ym_volume 70203b16a17869489070cb60cfa77e70f78263b5294f28ef7637f24a89eb33ca
fec1eae301ae9c6314cd35ff5615d7594b53020e2a55af3ac0a8dcd250adc5db  checks/omsci_ym_volume
e46778a442604a39fc4c49c3611a8526cf38e2eaf9e7f7ec181019e1939885f8  checks/omsci_ym_volume_publish
8deb1ad41f8bb9784e4639c7bc201f28ea1edbccae2955bff2aa72bdce8ea9c7  checks/su3_volume_collider
70203b16a17869489070cb60cfa77e70f78263b5294f28ef7637f24a89eb33ca  checks/real
QEMU_x86_64_PASS
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x7da50fca8faee0d9","root_digest":"0xda3af53bf31c55b1"}
```

## Strict scans of the 17 archive units, two colliders, reader and publisher

```text
su3_channel_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":13,"edges":16,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_folded_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":12,"edges":15,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_ir_gap_wave10_irrep15.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":228,"edges":811,"max_regs":16,"reg_warn":12,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_moving_window_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":4,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_orbit_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":34,"edges":59,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_pair_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":12,"edges":19,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_partition_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":14,"edges":26,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_score_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":5,"edges":5,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_shift_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":4,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_six_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":37,"edges":67,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_support_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":44,"edges":102,"max_regs":12,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_temporal_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":3,"max_regs":8,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_thermal_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":16,"edges":28,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_trace_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":11,"edges":15,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_uv_floor_wave4_joint_closure.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":57,"edges":180,"max_regs":14,"reg_warn":6,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_volume_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":14,"edges":19,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_window_archive.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":19,"edges":28,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_open_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":25,"edges":53,"max_regs":14,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_yang_mills_su3.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":33,"edges":53,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_volume.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":55,"edges":91,"max_regs":16,"reg_warn":1,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_volume_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## Sequential Mac execution trace before the typography edit

The final rerun on all four targets above uses the revised TeX punctuation and the same capsule.

Offsets in milliseconds compare the child clock sample with the end and start of the host call. Durations include host overhead. Each output was compared before proceeding.

```text
{"req_id":1,"t_lo":-11,"t_hi":148,"elapsed_ms":159,"step":"rows","rc":0}
{"req_id":2,"parent":1,"t_lo":-10,"t_hi":100,"elapsed_ms":110,"step":"source","rc":0}
{"req_id":3,"parent":2,"t_lo":-8,"t_hi":35,"elapsed_ms":43,"step":"report","rc":0}
{"req_id":4,"parent":3,"t_lo":-7,"t_hi":32,"elapsed_ms":39,"step":"seal","rc":0}
{"req_id":5,"parent":4,"t_lo":-8,"t_hi":28,"elapsed_ms":36,"step":"audit","rc":0}
{"req_id":6,"parent":5,"t_lo":-9,"t_hi":32,"elapsed_ms":41,"step":"tex","rc":0}
{"req_id":7,"parent":6,"t_lo":-8,"t_hi":30,"elapsed_ms":38,"step":"zen","rc":0}
{"req_id":8,"parent":7,"t_lo":-7,"t_hi":30,"elapsed_ms":37,"step":"cff","rc":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":8,"edges":7,"skew_lo":-7,"skew_hi":28,"cycle_found":false,"skew_conflict":false}
```

M. Drake Stapleton directed this work. OpenAI Codex developed the argument, formal proof, programs, checks and draft.
