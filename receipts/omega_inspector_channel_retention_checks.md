---
audit_metadata:
  paper_stem: channel_retention
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ChannelRetention.lean
  lean_verified: true
  lean_public_theorems: 73
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_trade, broken_model: "An equal count guarantees preservation of the protected positions", refuted: true}
    - {name: neg_ctrl_parent_only, broken_model: "A success unique to the parent can be ignored", refuted: true}
    - {name: neg_ctrl_empty, broken_model: "An empty window passes by its scores alone", refuted: true}
    - {name: neg_ctrl_net, broken_model: "Equal totals preclude a lost hit", refuted: true}
    - {name: neg_ctrl_growth, broken_model: "A larger total precludes a lost hit", refuted: true}
    - {name: neg_ctrl_both, broken_model: "The two interventions ending at 114 must have the same loss count", refuted: true}
    - {name: neg_ctrl_keyword, broken_model: "The two keyword contexts give identical digit contrasts", refuted: true}
    - {name: neg_ctrl_cancel, broken_model: "Three selected rounded terms alone recover the measured total", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57
  omh08_x0: "0xdee781d8866074d7"
  root_digest: "0xff72f177e40bf3bf"
---

# Inspector audit for Paired Channel Erasure and Individual Retention

I audited the executable witness and S9 publisher, then inspected the ten-stage trace and the exact 672-byte OMSC01 artifact. The calls below ran on the verified inputs. The hash after the platform line identifies the inspector. The last four digests bind the two sources, trace and capsule. In the byte comparison the position is one-based and the values are octal. The control flips one bit at zero-based offset 64.

For the other executable sources, see `replication/channel_retention/checks/inspector/`. The paired JSON files contain strict scan results on both hosts, including any register or bounds advisories. The full Lean dependencies and the rejected statements are in `checks/`. The hardware logs under `native/` distinguish the Pi 5 from the emulated x86 target.

## Apple Silicon

```text
Darwin arm64
a2bc244449fd22d66e9d87d41766e32a3c5f154a2ae1143ecd14350b12c9b53d
omega-inspector scan src/omsci_channel_retention.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":93,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector scan src/omsci_channel_retention_publish.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":35,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector inspect replication/channel_retention/chain.jsonl --json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
omega-inspector verify-capsule paper/channel_retention.omp --json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xdee781d8866074d7","root_digest":"0xff72f177e40bf3bf"}
cmp -l original bit-flipped
 65 216 217
omega-inspector verify-capsule bit-flipped --json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xdee781d8866074d7","root_digest":"0xff72f177e40bf3bf"}
rc=61
92f4dbf451d0acb6c70621d7e6a7729c6825f7e7c4310e4304334f4ab62420b2  src/omsci_channel_retention.om
8b609f0f978f5c54022f0427a1929c161332ece5ecf1506cf2907e2b86ab4805  src/omsci_channel_retention_publish.om
2536e8449f66fb18e162963061aa1906802d7550c1dca1836dc34313374b51d3  replication/channel_retention/chain.jsonl
11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57  paper/channel_retention.omp
```

## Spark CPU

```text
Linux aarch64
2b996a2f142ce66b74a3db24dfce50fe9047c922f028a19dae220ad8c14bf655
omega-inspector scan src/omsci_channel_retention.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":93,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector scan src/omsci_channel_retention_publish.om --strict --json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":35,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omega-inspector inspect replication/channel_retention/chain.jsonl --json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
omega-inspector verify-capsule paper/channel_retention.omp --json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xdee781d8866074d7","root_digest":"0xff72f177e40bf3bf"}
cmp -l original bit-flipped
 65 216 217
omega-inspector verify-capsule bit-flipped --json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xdee781d8866074d7","root_digest":"0xff72f177e40bf3bf"}
rc=61
92f4dbf451d0acb6c70621d7e6a7729c6825f7e7c4310e4304334f4ab62420b2  src/omsci_channel_retention.om
8b609f0f978f5c54022f0427a1929c161332ece5ecf1506cf2907e2b86ab4805  src/omsci_channel_retention_publish.om
2536e8449f66fb18e162963061aa1906802d7550c1dca1836dc34313374b51d3  replication/channel_retention/chain.jsonl
11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57  paper/channel_retention.omp
```

## Control outcomes

The valid trace passed without skew or a cycle. Both readers refused the altered capsule with status 61. The native replay also refused short and long images and returned 76 on `SWAP` and `GAIN`. Those tests permit a replacement at fixed total or a larger total with a prior loss. The explicit rejection logs, proof counterexamples and intentionally invalid statements remain separate.
