# Layer 2 Blind Specification — Clock-Free Causal Partial Order & Happens-Before Recovery

## System Semantics

1. **Workers & Private State**: Two logical workers (`A` and `B`) execute strictly sequential local steps (`local_seq = 0, 1, 2, ...`) on private, disjoint registers. There is no shared memory outside explicit message passing.
2. **Full-Logging Guarantee**: Every local update, send, and receive event is logged in its worker's local sequence. No global clock, wall-clock timestamp, or global interleaving index is exposed.
3. **Channel Semantics**:
   - **Standard & Held-Out Traces (`traces_standard.tsv`, `traces_heldout.tsv`, `trace_cycle_control.tsv`)**: Explicit directed **FIFO** message queues between `A` and `B`. Each unique `msg_id` (`m1`, `m2`, `m3`) is sent at most once and received at most once; a valid execution satisfies `SEND(m) < RECV(m)` (happens-before) and FIFO delivery order per channel.
   - **Step 5 Ablation (`step5_ablation_no_ids.tsv`)**: Explicitly **UNORDERED** mailbox (`A -> B`) carrying indistinguishable payloads. `msg_id` values on `SEND_1`, `SEND_2`, and `RECV_1` are replaced by `REDACTED`. Both sends occur in the trace and either could legally supply `RECV_1` under unordered mailbox semantics.
4. **Event Types**:
   - `UPD_*`, `USE_*`: local private register operations (`msg_id = -`)
   - `SEND_A`, `SEND_B`, `SEND_1`, `SEND_2`: enqueue message into channel/mailbox
   - `RECV_A`, `RECV_B`, `RECV_1`: dequeue message from channel/mailbox

## Provided Blind Datasets (`run_id\tworker\tlocal_seq\tevent_id\tevent_type\tmsg_id`)

- `traces_standard.tsv` (36 rows across 6 runs `std_00..std_05`): 2 workers × 3 events (`A0..A2`, `B0..B2`) with 1 FIFO message `m1` (`A1 -> B1`).
- `traces_heldout.tsv` (20 rows across 2 runs `ho_00..ho_01`): 2 workers × 5 events (`A0..A4`, `B0..B4`) with 2 FIFO messages `A -> B` (`m1`, `m2`) and 1 FIFO reply `B -> A` (`m3`).
- `trace_cycle_control.tsv` (6 rows, 1 run `cyc_00`): synthetic cycle-corrupted trace to verify causal DAG cycle detection.
- `step5_ablation_no_ids.tsv` (8 rows, 1 run `ab_00`): Step 5A ablation trace with 2 indistinguishable-payload sends (`A1: SEND_1`, `A3: SEND_2`) into an unordered mailbox and 1 receive (`B1: RECV_1`) with `msg_id = REDACTED`. (`step5_restored_ids.tsv` is held back until Step 5A predictions are frozen.)
