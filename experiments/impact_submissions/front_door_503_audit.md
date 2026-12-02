# Public Front-Door External-503 Root-Cause Investigation & Hardening Dossier

**Date:** 2026-12-02  
**Host:** Raspberry Pi 5 standalone pure-OM-2 edge (`hub`, `192.168.1.192`, WAN IPv4 `74.167.68.53`)  
**Endpoints Audited:** `https://www.aienos.com/library/` (`292,524 B`, `131` Zenodo library links) and `https://interplane.io/library/` (`197,631 B`, `131` Zenodo library links, `136` papers in `omega-principia` `HEAD=63a2246`)  
**Production Binary Updated:** `/usr/local/bin/omega-edge-v3-pi` (`442,500 B`, SHA-256 `00ea3e24ebd80fe7cbfac3605f12b0e71d6405b6cee2276615c8172e316a0681`, compiled from pure seeded OM-2 `~/work/pi-standalone/om/omega_edge_v3_pi.om` with zero C/gcc/libc/OpenSSL)

---

## 1. Executive Summary (Plain English)

External researchers and automated fetchers behind Envoy / BoringSSL / OpenSSL 3.5+ / FIPS TLS stacks reported:

> `503 upstream connect error or disconnect/reset before headers`

while local macOS `curl` calls returned `HTTP 200` in `43–48 ms`.

**Root Cause Identified & Reproduced:**  
`omega-edge-v3-pi`'s TLS 1.3 ClientHello parser (`ts_parse_ch_ks` + `ts_hs_flight_from_ch`) **only accepted `X25519` (`0x001d`) in the client's first `key_share` extension** and had **zero RFC 8446 §4.1.4 `HelloRetryRequest` (HRR) support** and **zero `secp256r1` (`0x0017`) `key_share` support** (even though constant-time P-256 ECDH `ecdh.om` was already compiled into the binary).

When modern external clients (OpenSSL 3.5+ defaulting to post-quantum hybrid `X25519MLKEM768` as sole initial `key_share` with `X25519` in `supported_groups`, or FIPS/Java/Envoy clients sending `secp256r1` first) connected, `omega-edge-v3-pi` immediately emitted **TLS Fatal Alert 40 (`handshake_failure`, `15 03 03 00 02 02 28`)** and closed the TCP socket before any HTTP headers were exchanged. Envoy egress proxies surface a pre-header TLS alert / reset verbatim as `503 upstream connect error or disconnect/reset before headers`.

**Fix Engineered in Pure Seeded OM-2 & Deployed Live (Zero Downtime):**
1. **RFC 8446 §4.1.4 `HelloRetryRequest` (HRR):** Added `ts_parse_ch_sg` (`supported_groups` ext `0x000a`), `ts_hrr_prep_tr` (RFC 8446 §4.4.1 `message_hash = [0xFE, 0, 0, hl] || Hash(CH1)` for both SHA-256 and SHA-384 cipher suites), `ts_fl_build_hrr` (RFC 8446 magic random `CF 21 AD 74 ... 33 9C`), per-connection HRR transcript state (`g_c_hrr_st`, `g_c_hrr_tr`), middlebox CCS skip before `CH2`, and strict single-HRR loop prevention.
2. **Direct 1-RTT `secp256r1` (`0x0017`) `key_share`:** Wired the existing constant-time ARMv8.2-safe `ecdh_pub_core` / `ecdh_shared_core` (`ts_ephem_p256`, `ts_sh_write_exts_p256`) so P-256-only clients complete TLS 1.3 in 1-RTT without even needing an HRR round trip.

---

## 2. Infrastructure & Pre-Fix Diagnostic Matrix

| Check | Pre-Fix Observation | Status |
|---|---|---|
| DNS `A` / `AAAA` (`www.aienos.com`, `aienos.com`, `interplane.io`) | `A = 74.167.68.53`, no `AAAA` (IPv4-only, no broken IPv6 path) | Clean |
| Pi 5 `ufw status` | `80/tcp` and `443/tcp` `ALLOW Anywhere` (IPv4 + IPv6) | Clean |
| `omega-sni` (`0.0.0.0:443`, 4 workers) | Handles fragmented 1,364-byte `MLKEM768+X25519` ClientHello split at `@1200` and `@10` bytes cleanly | Clean |
| `omega-edge-aienos` / `omega-edge-interplane` | `NRestarts=0` (aienos), `NRestarts=5` (interplane; zero OOM kills in `dmesg`); `4× SO_REUSEPORT` workers | Healthy |
| Static library docroots | `aienos.com/library/index.html` (`292,524 B`, 131 Zenodo links); `interplane.io/library/index.html` (`197,631 B`, 131 Zenodo links, Cards up to Paper 136) | Verified |
| `openssl s_client -tls1_3` (default X25519) | `rc=0`, `TLS_CHACHA20_POLY1305_SHA256`, `X25519` | PASS |
| `openssl s_client -tls1_3 -groups X25519MLKEM768:X25519` | **`rc=1`, `SSL alert number 40 (handshake_failure)`** | **FAIL (ROOT CAUSE #1)** |
| `openssl s_client -tls1_3 -groups P-256` | **`rc=1`, `SSL alert number 40 (handshake_failure)`** | **FAIL (ROOT CAUSE #2)** |
| `openssl s_client -tls1_3 -groups secp256r1:X25519` | **`rc=1`, `SSL alert number 40 (handshake_failure)`** | **FAIL (ROOT CAUSE #2)** |
| Raw TCP `MLKEM768`-only ClientHello (1,328 B) | **`15 03 03 00 02 02 28` (Fatal Alert 40 before headers)** | **REPRODUCED** |

---

## 3. Isolated Staging Verification (Before Touching Live Production)

Per `pi5-omega-edge` §6, the patched source (`~/work/omega-edge-hardening/om/omega_edge_v3_pi_hrr.om`, `335,363 B`) was compiled via `~/work/pi-standalone/bin/omc` (`rc=0`, `442,500 B`) and staged on isolated loopback port `127.0.0.1:18648` behind a PROXY v1 relay (`127.0.0.1:18649`) with zero impact on live `omega-edge.target`.

| Staging Test Profile | Result | HTTP / Body |
|---|---|---|
| `curl --tlsv1.3 --curves X25519` | `rc=0` | `HTTP 200`, `292,524 B`, `100.9 ms` |
| `curl --tlsv1.3 --curves X25519MLKEM768:X25519` (HRR -> X25519) | `rc=0` | `HTTP 200`, `292,524 B`, `105.6 ms` |
| `curl --tlsv1.3 --curves P-256` (Direct 1-RTT P-256) | `rc=0` | `HTTP 200`, `292,524 B`, `98.8 ms` |
| `curl --tlsv1.3 --curves X25519MLKEM768:P-256` (HRR -> P-256) | `rc=0` | `HTTP 200`, `292,524 B`, `105.1 ms` |
| `curl --tlsv1.3 --curves *X25519MLKEM768:*X25519` (Dual key_share) | `rc=0` | `HTTP 200`, `292,524 B`, `97.5 ms` |
| `openssl -tls1_3 -groups X25519MLKEM768:X25519 -ciphersuites TLS_AES_256_GCM_SHA384` | `rc=0` | `TLS_AES_256_GCM_SHA384`, `X25519` (SHA-384 HRR transcript verified) |
| Negative control: `-tls1_2` | `rc=1` | `SSL alert number 40` (fail-closed) |
| Negative control: `-tls1_3 -groups P-384` (unsupported group) | `rc=1` | `SSL alert number 40` (fail-closed) |

---

## 4. Live Production Deployment & Post-Fix Verification (0 503s)

Backup preserved at `/usr/local/bin/omega-edge-v3-pi.bak.pre-hrr` and `~/work/pi-standalone/om/omega_edge_v3_pi.om.bak.pre-hrr`. Binary replaced atomically (`cp -> .tmp -> chmod 0755 -> mv -f`) and only the 4 TLS vhost units (`omega-edge-aienos`, `omega-edge-interplane`, `omega-edge-apex`, `omega-edge-hopbot`) were rolling-restarted (`active`, zero downtime for `omega-sni` / `headscale` / `forged`).

### Post-Fix Live Matrix (`www.aienos.com:443` and `interplane.io:443` over `74.167.68.53`)

| Test Profile | `www.aienos.com` | `interplane.io` | Negotiated Group / Cipher |
|---|---|---|---|
| Default `X25519` | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `X25519`, `TLS_CHACHA20_POLY1305_SHA256` |
| `X25519MLKEM768:X25519` (HRR) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `X25519`, `TLS_CHACHA20_POLY1305_SHA256` |
| `X25519MLKEM768:X25519` + `AES_256_GCM_SHA384` (HRR) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `X25519`, `TLS_AES_256_GCM_SHA384` |
| `P-256` (1-RTT direct) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `prime256v1`, `TLS_CHACHA20_POLY1305_SHA256` |
| `secp256r1:X25519` (1-RTT direct) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `prime256v1`, `TLS_CHACHA20_POLY1305_SHA256` |
| `X25519MLKEM768:P-256` (HRR -> P-256) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `prime256v1`, `TLS_CHACHA20_POLY1305_SHA256` |
| `*X25519MLKEM768:*X25519` (Dual key_share) | **PASS (`rc=0`)** | **PASS (`rc=0`)** | `X25519`, `TLS_CHACHA20_POLY1305_SHA256` |
| Negative Control: `TLS 1.2` | Clean reject (`alert 40`) | Clean reject (`alert 40`) | TLS 1.3 strictly enforced |
| **32× Concurrent External Burst `/library/`** | **`32/32 HTTP 200` (`292,524 B`, `0` 503s)** | **`32/32 HTTP 200` (`197,631 B`, `0` 503s)** | 100% success |
