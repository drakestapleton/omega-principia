# GB10 Physical Execution Receipt — Layer 1 (`MICROKERNEL_SASS_PASS`)

- **verdict**: `MICROKERNEL_SASS_PASS`
- **timestamp_utc**: `2026-11-29T21:41:28Z`
- **host**: `spark-b87b` (NVIDIA DGX Spark GB10, `sm_121`, zero `nvidia.ko`, zero CUDA, zero C/Python)
- **vfio_holder**: `PID 125311` (`/home/drakestapleton/workspace/omega-gpu-vfio/bin/omega-vfio-compute 64 --reflex`, untouched; `/tmp/omega_vfio_kern.shm`, `KRN_MAGIC=5714301938159472177`)
- **spark_window_id**: `20261129T214128Z-09864d` (`agy-clockfree-l1`, `--lease 5 --gb10 exclusive --quiet none --wait`; `CLAIM`/`RELEASE` logged to `~/handoffs/BOARD.md` citing Drake's `2026-11-29T15:18:00-06:00` handoff)
- **compiler_pin**: `/tmp/cf-omega-mv-pin/seed/out/omc` (`sha256=85b84c6de85083e4d9d2368015c1ddcab3d863aada922be0e63d774dddf23134`)
- **toolchain**: pure seeded OM-2 `irsm121`, `sm121dis`, `bwhz_cli` compiled from pinned `omega-mv` into `~/workspace/clock-free-layers-20261129/bin/`

## Compiled Blackwell `sm_121` Microkernels (Private Vault)

| Artifact | Size (bytes) | Instructions (`sm121dis -b SM121`) | `bwhz_cli` Hazard Gate | SHA-256 |
|---|---:|---:|---|---|
| `scorer_private/layer_01/l01_kernel.sass` | `17408` | `1088` | `BWHZ PASS insns=1088 reachable=1080 hazards=0` | `e401280d01804f2f78c7d5c05c810e50b79f482e54187e449d5cb8c5d513dbd8` |
| `scorer_private/layer_01/l01_mutant.sass` | `17408` | `1088` | `BWHZ PASS insns=1088 reachable=1080 hazards=0` | `dfbfcfa00645fa65834170c7c6bcd2a2418aefcb02ac54feb97ef1b352188a93` |

## Live Physical GB10 Telemetry & Negative Control

| Metric | Value |
|---|---|
| Total physical GB10 launches (`nth=1, bx=64, gpr=128, in=64B, out=16B`) | `56` (24 training + 24 held-out + 8 mutant negative control) |
| Training rows exported (`dataset_A_ordered.tsv`, `dataset_B_shuffled.tsv`) | `146` across 8 runs (`5` complete closed reversible cycles verified on GB10) |
| Held-out truth rows generated (`scorer_private/layer_01/heldout_truth.tsv`) | `132` (`12` runs × `t=0..10`; `10` unseen + `2` seen starts) |
| Bit-exact host vs. physical GB10 step parity | `263/263` (`100%`) |
| 1-constant mutant live negative control (`l01_mutant.sass`) | `PASS` (`mutant_diff=3/8` training starts diverged on 7-step GPU rollout) |
| GPU trap / fault | `max_trap=0`, `fault=0x0` (`0x00000000`) |
| Launch latency (`min_ns` .. `max_ns`) | `15424 ns` .. `899460 ns` |
| Kernel dmesg / XID gate (`sudo -n dmesg`) | `DMESG_BASE=1520`, `DMESG_AFTER=1520`, `XID_BEFORE=0`, `XID_AFTER=0`, `XID_DELTA=0` |

## Blind Public Export SHA-256 Receipts

| File | Rows (excl. header) | SHA-256 |
|---|---:|---|
| `public_obs/layer_01/dataset_A_ordered.tsv` | `146` | `9ff6349cbad61a955ed6d905896bd53ed7bf8424db4529dcd467c6c364e58f6f` |
| `public_obs/layer_01/dataset_B_shuffled.tsv` | `146` | `4c54f214b07a1610acd86284f09ce1d2f7808713fe59e865f4f6bc83a3c3713c` |
| `public_obs/layer_01/heldout_starts.tsv` | `12` | `c8ddde98b5fd714443dfba7b42dde73c5ba9c9128da92a7a1318c0ec15886c11` |

*Epistemic firewall note: Zero hidden rule parameters, seeds, or held-out ground-truth trajectories are disclosed in this receipt or in `public_obs/layer_01/`.*
