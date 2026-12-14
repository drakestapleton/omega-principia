---
audit_metadata:
  paper_stem: qwen4_router_replay
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/RouterReplay.lean
  lean_verified: true
  lean_public_theorems: 43
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_eight, broken_model: "Eight leaders before the removal always protect a top eight test", refuted: true}
    - {name: neg_ctrl_tied, broken_model: "The ID of a tied competitor is immaterial", refuted: true}
    - {name: neg_ctrl_omit, broken_model: "Dropping a higher competitor leaves the rank unchanged", refuted: true}
    - {name: neg_ctrl_unsigned, broken_model: "Negating a positive contribution can leave its score unchanged", refuted: true}
    - {name: neg_ctrl_union, broken_model: "The two changed counts can be added without subtracting their intersection", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce
  omh08_x0: "0xce4c0c84c052a6bf"
  root_digest: "0x7d34fbcaf5652c26"
---

# Inspector audit for When Can a Router Reuse a Single Row Test?

I audited the executable witness and S9 publisher, then inspected the ten-stage trace and the exact 672-byte OMSC01 artifact. The calls below ran on the verified inputs. The hash after the platform line identifies the inspector. The last four digests bind the two sources, trace and capsule. In the byte comparison the position is one-based and the values are octal. The control flips one bit at zero-based offset 64.

For the other executable sources, see `replication/qwen4_router_replay/checks/inspector/`. The paired JSON files contain strict scan results on both hosts, including any register or bounds advisories. The full Lean dependencies and the rejected statements are in `checks/`. The hardware logs under `native/` distinguish the Pi 5 from the emulated x86 target.

## Apple Silicon

```text
Darwin arm64
a2bc244449fd22d66e9d87d41766e32a3c5f154a2ae1143ecd14350b12c9b53d
omega-inspector scan src/omsci_qwen4_router_replay.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":92,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector scan src/omsci_qwen4_router_replay_publish.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":35,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector inspect replication/qwen4_router_replay/chain.jsonl --json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
omega-inspector verify-capsule paper/qwen4_router_replay.omp --json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xce4c0c84c052a6bf","root_digest":"0x7d34fbcaf5652c26"}
cmp -l original bit-flipped
 65 373 372
omega-inspector verify-capsule bit-flipped --json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xce4c0c84c052a6bf","root_digest":"0x7d34fbcaf5652c26"}
rc=61
c5ff715ed7900073c89c12c0a8d113f5e8049c8fddf7e2f255050707e72adf4e  src/omsci_qwen4_router_replay.om
18763f854b915600c4d38fe7b8736903117d9c452c64460de347796e1e33373f  src/omsci_qwen4_router_replay_publish.om
f759335bdf2c4e864f147f38c261b19fcc032c227b108357a015890b373fcc56  replication/qwen4_router_replay/chain.jsonl
488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce  paper/qwen4_router_replay.omp
```

## Spark CPU

```text
Linux aarch64
2b996a2f142ce66b74a3db24dfce50fe9047c922f028a19dae220ad8c14bf655
omega-inspector scan src/omsci_qwen4_router_replay.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":92,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector scan src/omsci_qwen4_router_replay_publish.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":35,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector inspect replication/qwen4_router_replay/chain.jsonl --json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
omega-inspector verify-capsule paper/qwen4_router_replay.omp --json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xce4c0c84c052a6bf","root_digest":"0x7d34fbcaf5652c26"}
cmp -l original bit-flipped
 65 373 372
omega-inspector verify-capsule bit-flipped --json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xce4c0c84c052a6bf","root_digest":"0x7d34fbcaf5652c26"}
rc=61
c5ff715ed7900073c89c12c0a8d113f5e8049c8fddf7e2f255050707e72adf4e  src/omsci_qwen4_router_replay.om
18763f854b915600c4d38fe7b8736903117d9c452c64460de347796e1e33373f  src/omsci_qwen4_router_replay_publish.om
f759335bdf2c4e864f147f38c261b19fcc032c227b108357a015890b373fcc56  replication/qwen4_router_replay/chain.jsonl
488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce  paper/qwen4_router_replay.omp
```

## Control outcomes

The valid trace passed without skew or a cycle. Both readers refused the altered capsule with status 61. The native replay also refused short and long images and returned 76 on `EIGH` and `TIES`. Those tests substitute an insufficient leader count and a weak bound at a tie. The explicit rejection logs, proof counterexamples and intentionally invalid statements remain separate.
