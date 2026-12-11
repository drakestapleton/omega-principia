# Omega-Inspector Static, Capsule & 3-Node Parity Receipt (Paper #585: omega_superopt_cross_domain)
Timestamp UTC: 2026-12-11T15:38:46Z

## Static Scan
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":26,"edges":38,"max_regs":15,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}

## Capsule Verification
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x9cd53592597f9fba","root_digest":"0x6be40a1fec09f190"}
3NODE_PHYSICAL_OMP_SHA256=7774e7c5236cc57f17eb7e298a28b6fa04a4876cf2a8f3c0c1987f8566d80ce6 (Apple Silicon a64macos == DGX Spark Grace a64linux == Raspberry Pi 5 Cortex-A76 a64linux)
PUB_TAMPER_1BIT_RC=61 | LEAN4_DUAL_NODE=17/17 (Lean 4.32.2 + Lean 4.36.0, 0 sorry, 0 native_decide, 0 warnings, 7 NC)
