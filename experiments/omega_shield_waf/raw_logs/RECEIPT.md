# `omega-shield` Hardware Verification & Head-to-Head Benchmark Receipt

- **Claim State:** `VERIFIED`
- **Environment Tag:** `MEASURED_DGX_SPARK_GRACE_A64`
- **Timestamp (UTC):** `2026-11-27T00:39:26Z`
- **Host:** `Linux spark-b87b 7.0.0-1019-nvidia #19~24.04.2-Ubuntu SMP PREEMPT_DYNAMIC Sun Sep  6 18:35:11 UTC 2 aarch64`
- **Pinned CPU:** `taskset -c 15` — single **ARM Cortex-X925** core (`r0p1`, `3.90 GHz` max, shared-host isolated; `/dev/aien-gpu` untouched)
- **Toolchains:**
  - Seeded OM-2 compiler: `~/canon/omega-mv/seed/out/omc` (from `omega-mv` commit `064206650e3733a1f11f3607a7888b485cfa24a8`, SHA-256 `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`)
  - Pinned FIPS 180-4 SHA-256 unit: `~/canon/omega-mv/seed/ng/sha256.om` (SHA-256 `d1493267d0c2e5f574c0a5634e81e122b17322ac05f67b3b3a8034bc39097c5e`, used unmodified)
  - C reference compiler: `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` (`gcc -O3 -mcpu=native -Wall -Wextra`)
  - Python baseline: `Python 3.12.3` (`re`, `hashlib`)

---

## 1. Static Binary Footprint & Linkage

| Binary | Language / Compiler | Size (Bytes) | Size (KiB) | Linkage / Dependencies | SHA-256 |
|---|---|---:|---:|---|---|
| **`bin/omega-shield`** | **Pure seeded OM-2 (`omc`)** | **36,912** | **36.05** | **Static AArch64 ELF, zero libc, zero heap** | `905fee269f6a5334565ed52ceafeab7d5494142d7b7052542a28553c2dbf9612` |
| `bin/shield-gate` | Pure seeded OM-2 (`omc`) | 40,612 | 39.66 | Static AArch64 ELF, zero libc | `5b0cf09ed38f98cda6fab01361faf6711e5fd3e18daabe25bbc5e1eb5bcc0666` |
| `bin/shield-bench` | Pure seeded OM-2 (`omc`) | 54,176 | 52.91 | Static AArch64 ELF, zero libc | `ae232d1723f184541d1081d08333086feaab1e845b6cf0a64ac829e4cd86d9b8` |
| Custom WAF rule ELF | Pure seeded OM-2 (`omc`) | **596** | **0.58** | Static AArch64 ELF (`execpure` guest) | dynamic per rule |
| `bin/shield-ref` | C11 (`gcc -O3 -mcpu=native`) | 72,408 | 70.71 | Dynamic PIE (`libc.so.6` = `1,722,920 B`) | — |
| `bin/shield-ref-stripped` | C11 (`gcc -O3 -mcpu=native`, stripped) | 67,504 | 65.92 | Dynamic PIE (`libc.so.6` = `1,722,920 B`) | — |

`bin/omega-shield` (`36,912 B`) is `1.83×` smaller than stripped `bin/shield-ref` (`1.96×` smaller than unstripped) on disk and eliminates the `1,722,920 B` (`1.64 MiB`) `libc.so.6` runtime dependency entirely.

---

## 2. Negative / Refusal Security Gate (`taskset -c 15 ./bin/shield-gate`)

Observed output (`exit 0`):

```text
SHIELD-GATE PASS: sha256=OK clean=OK l4_drop=OK l7_sqli_xss_trav_cmd=OK redos_4096_linear=OK oob_trap103=OK execpure_benign_memo=OK execpure_hostile_fopen_sock=OK forensic_1bit_tamper=OK
```

| Gate Check | Control Tested | Expected | Observed | Verdict |
|---|---|---|---|---|
| G1: FIPS 180-4 SHA-256 KAT | `SHA256("abc")` | `ba7816bf...f20015ad` | Exact match | **PASS** |
| G2: Clean HTTP/1.1 | Normal `GET`/`POST` JSON traffic | `ALLOW` (`rule 0`) | `0` | **PASS** |
| G3: L4 Firewall Drops | Truncated (`8 B`), oversize (`5000 B`), len-spoof (`rule 1`); TCP NULL/SYN+FIN/XMAS (`rule 2`); SSH 22/RDP 3389/proto 99 (`rule 3`) | Exact rule IDs | Exact match | **PASS** |
| G4: L7 WAF + Case Evasion | SQLi (`10`), XSS (`20`), Path Traversal (`30`), Cmd/JNDI (`40`), `q=aaaaaaa;` (`50`), mixed case (`uNiOn`, `<ScRiPt>`, `%2E%2E`, `${JnDi:`) | Exact rule IDs | Exact match | **PASS** |
| G5: ReDoS Linearity Guard | `"GET /api/search?q=" + "a"*4096 + "!"` | `ALLOW`, `<100 µs`, linear vs `N=256` | `6.75 µs`, `14.3×` vs `N=256` | **PASS** |
| G6: Hardware Bounds Trap | OOB read `get buf 32` on `16 B` slab inside `execpure` | `exit 103` (Trap 3 `BOUNDS`) | **`rc = 103`** | **PASS** |
| G7: Benign Custom Rule + Memo | `596 B` custom `X-EVIL:` rule on clean (`0`) & evil (`1`), repeat hits `OMEGA-MEMO` | `rc=0`, `rc=1`, `hit=1` | Exact match | **PASS** |
| G8: Hostile Custom Rules | `fopen("/etc/passwd")` & `socknew(AF_INET, SOCK_STREAM, 0)` inside `execpure` | Denied/non-zero; firewall alive | **`rc = 1` (`-EPERM`)** | **PASS** |
| G9: 1-Bit Forensic Tamper | Flip 1 bit in `pkt_sha[0]`, `rule[0]`, `hash[0]`, and `head[31]`; restore | All 4 caught (`rc != 0`); restored `rc = 0` | Exact match | **PASS** |

### Positive-vs-Sandbox Control (`scripts/run_bench.py` via `bin/omega-shield --eval-rule`)

The exact same compiled static ELF binaries were run **unsandboxed** directly on CPU 15 vs **inside `execpure`** via `./bin/omega-shield --eval-rule`:

| Custom Rule ELF | ELF Bytes | Unsandboxed `rc` | Inside `execpure` Rule `rc` | Firewall CLI `exit` | Meaning |
|---|---:|---:|---:|---:|---|
| `fopen("/etc/passwd")` | 512 B | **`0`** (read succeeded) | **`1`** (`-EPERM`) | `0` (survived) | Landlock ABI-3 / seccomp-BPF blocked filesystem access |
| `socknew(AF_INET, SOCK_STREAM, 0)` | 348 B | **`0`** (socket opened) | **`1`** (`-EPERM`) | `0` (survived) | seccomp-BPF blocked network socket creation |
| Benign `X-EVIL:` header inspector | 596 B | `1` (`DROP`) | `1` (`DROP`) | `0` (survived) | Pure stdin/stdout rule ran identically inside sandbox |

---

## 3. 200,000-Packet Corpus & 3-Way Bit-Exact Parity

- **Deterministic Generator:** `scripts/gen_corpus.py` (`seed = 0x534849454C443031`)
- **Corpus Size & Digest:** `200,000` framed L4+L7 packets, `36,585,333` bytes (`36.59 MB`), SHA-256 `d385c31c416a1924fa5ba6ae2ee361aa497ab78c2959307c57a5ff593212ea89`
- **Traffic Mix:** `170,000` allowed (`169,000` clean HTTP/1.1 + `500` adversarial `"a"*4096+"!"` + `500` adversarial `"a"*512+"!"`) and `30,000` attacks (`RULE_1=3000`, `RULE_2=3000`, `RULE_3=3000`, `RULE_10=6000`, `RULE_20=5000`, `RULE_30=4000`, `RULE_40=4000`, `RULE_50=2000`).
- **DFA States:** `107` states (`107 × 256 = 27,392` active table bytes).
- **3-Way Bit-Exact Parity (all 3 interleaved runs × 3 engines + live `./bin/omega-shield --inspect` stream):**
  - `VERDICT_SHA256 = f7eeac491626daf32ac4e123bdce9261d33a3b0aea129723397ccde9f59f4111` (identical across OM-2, C, Python)
  - `FORENSIC_HEAD_SHA256 = cc09ad4dc0deacb262b6229404b406f8338d16b3908c7066725dc420005301e9` (identical across OM-2, C, Python, and `./bin/omega-shield --inspect`)
  - `FORENSIC_VERIFY_RC = 0` over all `30,000 / 30,000` stored chain entries (OM-2 median verify: `73,623,853 ns` = `73.62 ms` = `407,476 links/sec`; C `-O3` median verify: `19,994,748 ns` = `19.99 ms`).

---

## 4. Head-to-Head Benchmark Results (3 Interleaved Runs, `taskset -c 15`)

### Medians Across 3 Interleaved Runs

| Metric | Pure-OM-2 `omega-shield` | C `gcc -O3 -mcpu=native` | Python 3.12 `re` | OM-2 vs C | OM-2 vs Python |
|---|---:|---:|---:|---:|---:|
| **DFA-Only Throughput (pkts/sec)** | **4,525,652** | 4,959,194 | 129,878 | **91.26%** | **34.85× faster** |
| **DFA-Only Wire Rate (MB/s / Gbps)** | **827.86 / 6.62** | 907.17 / 7.26 | 23.76 / 0.19 | 91.26% | 34.85× |
| **DFA-Only Mean Latency (ns/pkt)** | **220** | 201 | 7,699 | +19 ns | 35.0× lower |
| **DFA-Only Per-Pkt `p50` / `p99` / `p99.9` / `max` (ns)** | 336 / 432 / 6,880 / 9,473 | 192 / 288 / 6,400 / 106,017 | 7,616 / 10,640 / 230,226 / 235,314 | see caveat 3 | 22.7× / 24.6× |
| **DFA + SHA-256 Chain Throughput (pkts/sec)** | **721,794** | 1,943,997 | 129,766 | **37.13%** | **5.56× faster** |
| **DFA + SHA-256 Chain Mean Latency (ns/pkt)** | **1,385** | 514 | 7,706 | 2.69× slower | 5.56× lower |
| **DFA + Chain Per-Pkt `p50` / `p99` / `p99.9` / `max` (ns)** | 352 / 5,280 / 96,241 / 96,241 | 208 / 1,456 / 24,065 / 26,896 | 7,568 / 10,624 / 230,353 / 242,354 | see caveat 2 & 3 | 21.5× / 2.0× |

### All 9 Raw Interleaved Runs

| Run | Engine | DFA pkts/s | DFA total ns | Full+Chain pkts/s | Full total ns | DFA p50/p99/max ns | Full p50/p99/max ns |
|---:|---|---:|---:|---:|---:|---|---|
| 1 | OM-2 | 4,525,652 | 44,192,521 | 721,899 | 277,046,776 | 336 / 432 / 150,033 | 352 / 5,264 / 232,546 |
| 2 | OM-2 | 4,443,169 | 45,012,910 | 721,431 | 277,226,670 | 336 / 432 / 9,456 | 352 / 5,280 / 94,785 |
| 3 | OM-2 | 4,530,915 | 44,141,194 | 721,794 | 277,087,248 | 336 / 432 / 9,473 | 352 / 5,280 / 96,241 |
| 1 | C `-O3` | 4,963,865 | 40,291,177 | 1,947,129 | 102,715,310 | 192 / 288 / 126,209 | 208 / 1,456 / 91,904 |
| 2 | C `-O3` | 4,949,923 | 40,404,668 | 1,943,734 | 102,894,721 | 192 / 288 / 106,017 | 208 / 1,456 / 26,465 |
| 3 | C `-O3` | 4,959,194 | 40,329,131 | 1,943,997 | 102,880,786 | 192 / 288 / 8,688 | 208 / 1,456 / 26,896 |
| 1 | Python 3 | 129,750 | 1,541,416,066 | 129,675 | 1,542,309,020 | 7,616 / 10,624 / 233,921 | 7,600 / 10,625 / 242,354 |
| 2 | Python 3 | 129,910 | 1,539,516,787 | 130,084 | 1,537,460,693 | 7,601 / 10,640 / 449,411 | 7,568 / 10,624 / 249,490 |
| 3 | Python 3 | 129,878 | 1,539,896,437 | 129,766 | 1,541,229,713 | 7,616 / 10,640 / 235,314 | 7,568 / 10,624 / 235,378 |

---

## 5. Adversarial ReDoS Latency Comparison (`"GET /api/search?q=" + "a"*N + "! HTTP/1.1\n..."`)

| `N` (`'a'`s) | Pure-OM-2 DFA (ns) | C `-O3` DFA (ns) | Python 3 `re` Exponential `q=(a+)+;` (ns) | Python 3 `re` Quadratic `q=a+.*a+;` (ns) | Python 3 `re` Safe `q=a+;` (ns) |
|---:|---:|---:|---:|---:|---:|
| 16 | 81 | 46 | 1,538,055 | — | — |
| 20 | 86 | 51 | 24,482,853 | — | — |
| 22 | 89 | 52 | 97,684,650 | — | — |
| 24 | 93 | 55 | 390,165,515 | — | — |
| 26 | 96 | 57 | 1,564,839,147 | — | — |
| 28 | 99 | 59 | 6,270,532,116 (`63,338,708×`) | — | — |
| 64 | 159 | 107 | — | 47,498 | — |
| 256 | 471 | 404 | — | 2,010,613 | — |
| 1024 | 1,727 | 1,589 | — | 116,428,087 | — |
| **4096** | **6,750** (`1.63 ns/B`, `613.6 MB/s`) | **6,327** (`93.73%` parity) | **TIMEOUT KILLED AT 3.0 s (`3,001,007,849 ns`)** | **7,095,196,719 (`1,051,140×`)** | **229,907 (`34.06×`)** |

---

## 6. `execpure` Custom WAF Rule + `OMEGA-MEMO` Timings (3-Run Medians)

| Stage | Run 1 (ns) | Run 2 (ns) | Run 3 (ns) | Median (ns) | Median (µs) |
|---|---:|---:|---:|---:|---:|
| Cold compile (`omc`) + `execpure` | 1,131,064 | 1,132,874 | 1,162,532 | **1,132,874** | **1,132.9 µs** |
| Compile-only (`omc` → `596 B` ELF) | 435,755 | 450,377 | 441,870 | **441,870** | **441.9 µs** |
| Warm pre-compiled `596 B` ELF in `execpure` | 658,925 | 615,261 | 533,000 | **615,261** | **615.3 µs** |
| **`OMEGA-MEMO` verified cache hit** | 8,602 | 8,646 | 8,658 | **8,646** | **8.65 µs** |

- `OMEGA-MEMO` speedup: **`131.03×`** vs cold compile+`execpure`, **`71.16×`** vs warm `execpure`.

---

## Honest Caveats & Limits

1. **Userspace framed slab vs live NIC ingress:** Benchmarks inspect pre-loaded memory-slab L4+L7 frames (`rx_slab`, 16 MiB batches) with zero disk I/O inside the timed window. Production wire deployment at NIC line rate requires integrating a kernel bypass/packet capture frontend (AF_XDP, DPDK, or Aienux NIC ring) plus TCP stream reassembly and TLS termination (not implemented in this standalone inspector).
2. **SHA-256 chain throughput gap vs C `-O3` (`37.13%`):** `omega-shield` uses the pinned `~/canon/omega-mv/seed/ng/sha256.om` verbatim for provenance. Because `sha256.om` executes un-inlined scalar OM-1/OM-2 helper calls per round (zero ARMv8 `SHA256H` hardware instructions), full-chain throughput is `721,794 pkts/s` vs C `-O3`'s `1,943,997 pkts/s` (`2.69×` faster via GCC inlining). Notably, Python's `hashlib.sha256` calls OpenSSL's ARMv8 SHA2 hardware instructions, yet Python's interpreter + `re` overhead keeps it `5.56×` slower end-to-end than Pure-OM-2 (`129,766 pkts/s`).
3. **Per-packet `monons` syscall overhead in `p50`/`p99` histograms:** In OM-2, `monons` invokes the Linux `clock_gettime` syscall directly (measured baseline `116 ns/call` on Spark CPU 15), whereas glibc's `clock_gettime` uses the userspace vDSO (~20 ns). Consequently, OM-2's per-packet `p50 = 336 ns` (DFA) includes ~116 ns of measurement syscall overhead above the true `220 ns` batch-averaged inspection cost; similarly, `p99.9` and `max` reflect the 500× 4,185-byte ReDoS packets (`~6.75 µs` DFA; `~96 µs` when oversized Rule-1 `4.6 KB` frames trigger SHA-256 chaining) plus occasional Linux `PREEMPT_DYNAMIC` OS timer interrupts (visible as single `106–150 µs` spikes in both OM-2 run 1 and C runs 1–2).
4. **Python 3 `re` corpus fairness:** In the 200,000-packet throughput benchmark, Python 3 `re` was given a **non-backtracking-safe** combined regex (`q=a+;`) so it could finish all 200,000 packets (including all 500× `"a"*4096+"!"` packets) with 100% bit-exact parity. Had Python used the mathematically equivalent vulnerable regex `q=(a+)+;`, it would have hung indefinitely on the very first `N = 4096` packet. Both safe and vulnerable Python regex timings are reported separately above.
5. **Fixed table capacities & single-core isolation:** The current DFA supports up to `256` states (`107` used), max inspected frame `4,608 B`, `32,768` stored verifiable forensic log entries in RAM (running `fc_head` continues unconditionally past 32,768 drops), and `32` `OMEGA-MEMO` slots. All measurements were strictly pinned to a single Cortex-X925 core (`taskset -c 15`) on a shared host; multi-core scaling across all 10 X925 cores was not benchmarked to respect shared-host isolation.
6. **Custom `execpure` rule scope:** `execpure` sandboxes untrusted rules with Linux Landlock ABI-3 + seccomp-BPF + 7 `prlimit64` ceilings (blocking filesystem/network syscalls with `-EPERM`), which is Linux-kernel-specific and adds ~615 µs/invocation on cache misses (`8.65 µs` on `OMEGA-MEMO` hits); custom rules are therefore intended for slow-path / suspicious-request deep inspection or memoized policy checks rather than running uncached on every 4.5M/s fast-path packet.
