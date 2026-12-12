# Hardware Verification Receipt — `omega-arm9-silicon` (DGX Spark Grace Cortex-X925, CPU 18)

**Verdict:** `PASS` (Physical Silicon Verified on DGX Spark `CPU 18` — 36/36 NIST/RFC 3720/IEEE vector checks with `0` mismatches, 9/9 pure-Omega positive + negative hardware silicon proofs, 6/6 `objdump` opcode & `readelf` W^X + `BTI, PAC` audits, 9/9 2× bit-exact reproducible builds, `0` `.c`/`.h` files).

---

## 1. Machine, Compiler & Reproducibility Identity

| Field | Measured Value |
|---|---|
| Host | `spark-b87b` (NVIDIA DGX Spark) |
| Kernel | Linux `7.0.0-1019-nvidia` (`aarch64`) |
| Pinned CPU | `CPU 18` (`taskset -c 18`) |
| CPU Core | `ARM Cortex-X925 r0p1` (`CPU implementer 0x41`, `CPU part 0xd85`) |
| Core Frequency | `3,900,000 kHz` (`3.90 GHz`, `scaling_cur_freq == scaling_max_freq`) |
| ARMv9.2 CPU Flags | `aes pmull sha1 sha2 crc32 sha3 sm3 sm4 sha512 sve sve2 sveaes svepmull svebitperm svesha3 svesm4 svei8mm svebf16 dit paca pacg bti sb` |
| Kernel Security Config | `CONFIG_ARM64_PTR_AUTH=y`, `CONFIG_ARM64_PTR_AUTH_KERNEL=y`, `CONFIG_ARM64_BTI=y` |
| Seeded Compiler (`omc`) | `~/canon/omega-mv/seed/out/omc` (`omega-mv` commit `65dcf714a4d1a832d5e1a33a425ddbf50530ec09`) |
| `omc` SHA-256 | `28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072` (`962,240 B`) |
| C / Header Files in Repo | `0` (verified via `find . -name '*.c' -o -name '*.h'`) |
| 2× Build Determinism | `REPRO_2X=BIT_EXACT_9_OF_9` (all 3 `omc`-compiled tools + all 6 emitted ELF64 engines byte-identical across clean rebuilds) |

---

## 2. Binary Inventory, Sizes, SHA-256 & Opcode Audit

All 6 ARMv9.2 silicon binaries are emitted directly by pure seeded-Omega `bin/om-arm9-emit` (`src/om_arm9_emit.om`) with **zero `gcc`, zero `as`, zero `ld`, zero `libc`**, W^X segments (`PT_LOAD R E` + `PT_LOAD RW `, zero `RWE`), and `NT_GNU_PROPERTY_TYPE_0` (`AArch64 feature: BTI, PAC`).

| Binary | Producer | Size (Bytes) | SHA-256 | Verified ARMv9.2 Opcodes (`objdump -D`) |
|---|---|---:|---|---|
| `om-arm9-emit` | `omc < src/om_arm9_emit.om` | `88,860` | `7993c56e57a032be225b553c1205f2396ddea6569534fe90b1f247a9a97a2f85` | Pure OM-2 ARMv9.2 compiler/emitter |
| `om-sw-crypto` | `omc < src/om_sw_crypto.om` | `67,124` | `eadbf64801f6a5e41ab742598b7e16c89553d430d3b3fa72e562e2e117776067` | Pure OM-2 scalar baselines |
| `omega-arm9-verify` | `omc < src/omega_arm9_verify.om` | `4,856` | `50ca9f206f53eac3c4f03ec76989eb06d80c1205fa42f47536c181b9bce69713` | Pure OM-2 `fork`/`execprog`/`waitpid` supervisor |
| `arm9_sha256_hw` | `om-arm9-emit` | **`2,652`** | `c3ba0f691b1da9430a530059b4d317c64ba44c2704fe4b6867cd009aa9c981a0` | `sha256h` (32), `sha256h2` (32), `sha256su0` (24), `sha256su1` (24), `rev32` (10) |
| `arm9_sha3_hw` | `om-arm9-emit` | **`2,288`** | `dfcd057d1873161eeaaecb7d15a9e49867c9125f8bd9e6d4b972e17d64d7be0e` | `eor3` (10), `rax1` (5), `xar` (25), `bcax` (25) |
| `arm9_aes256_hw` | `om-arm9-emit` | **`2,896`** | `8c34c5c2db49a18491fe9f73bf0c4d78a9c1d35a6b2ffc73c28580d5e384c9ee` | `aese` (72), `aesmc` (65), `aesd` (14), `aesimc` (26) |
| `arm9_crc32_hw` | `om-arm9-emit` | **`1,744`** | `88b5ca237b198735f4fa1b6c4a5edabe4fc4085d6c4a229141dd48855ddf7ceb` | `crc32cx` (5), `crc32cb` (1), `crc32x` (5), `crc32b` (1) |
| `arm9_dit_hw` | `om-arm9-emit` | **`1,260`** | `69d816cf7445a31e4c2a6c0b97694cbbd5243da18c42cbd061c63084780e55ed` | `msr dit, #0x1` (1), `msr dit, #0x0` (1), `mrs dit` (4), `aese` (2), `sha256h` (2) |
| `arm9_pac_bti_hw` | `om-arm9-emit` | **`1,616`** | `f31836df0a6631f100f4971b259d43bf40b25c0debc9b4b459f7a406ca5bd6fd` | `paciasp` (1), `autiasp` (1), `bti jc` (1) |

### Independent `readelf -l -n` Audit (`arm9_pac_bti_hw`)

```text
Elf file type is EXEC (Executable file)
Entry point 0x400140
There are 4 program headers, starting at offset 64

Program Headers:
  Type           Offset             VirtAddr           PhysAddr
                 FileSiz            MemSiz              Flags  Align
  LOAD           0x0000000000000000 0x0000000000400000 0x0000000000400000
                 0x0000000000000650 0x0000000000000650  R E    0x1000
  LOAD           0x0000000000000000 0x0000000010000000 0x0000000010000000
                 0x0000000000000000 0x0000000009000000  RW     0x10000
  NOTE           0x0000000000000120 0x0000000000400120 0x0000000000400120
                 0x0000000000000020 0x0000000000000020  R      0x8
  GNU_PROPERTY   0x0000000000000120 0x0000000000400120 0x0000000000400120
                 0x0000000000000020 0x0000000000000020  R      0x8

Displaying notes found at file offset 0x00000120 with length 0x00000020:
  Owner                Data size 	Description
  GNU                  0x00000010	NT_GNU_PROPERTY_TYPE_0
      Properties: AArch64 feature: BTI, PAC
```

### Independent `objdump -D` Disassembly Excerpts

```text
--- arm9_sha256_hw ---
 530:	5e094020 	sha256h	q0, q1, v9.4s
 534:	5e095101 	sha256h2	q1, q8, v9.4s
 538:	5e2828a4 	sha256su0	v4.4s, v5.4s
 53c:	5e0760c4 	sha256su1	v4.4s, v6.4s, v7.4s

--- arm9_sha3_hw ---
 458:	ce052819 	eor3	v25.16b, v0.16b, v5.16b, v10.16b
 ...
 (5x rax1, 25x xar, 25x bcax)

--- arm9_aes256_hw ---
 444:	4e284843 	aese	v3.16b, v2.16b
 4a0:	4e287800 	aesimc	v0.16b, v0.16b
 (72x aese, 65x aesmc, 14x aesd, 26x aesimc)

--- arm9_crc32_hw ---
 454:	9ac35c42 	crc32cx	w2, w2, x3
 498:	1ac35042 	crc32cb	w2, w2, w3
 4c0:	9ac34c42 	crc32x	w2, w2, x3

--- arm9_dit_hw ---
 390:	d53b42b3 	mrs	x19, dit
 394:	d503415f 	msr	dit, #0x1
 398:	d53b42b4 	mrs	x20, dit
 3b8:	4e284820 	aese	v0.16b, v1.16b
 3bc:	4e286800 	aesmc	v0.16b, v0.16b
 3c0:	5e024020 	sha256h	q0, q1, v2.4s
 3c4:	5e025001 	sha256h2	q1, q0, v2.4s

--- arm9_pac_bti_hw ---
 474:	d503233f 	paciasp
 4d0:	d50323bf 	autiasp
 4dc:	d50324df 	bti	jc
```

---

## 3. Bit-Exact NIST / RFC 3720 / IEEE Vector Proofs (`36/36 PASS`, `0` Mismatches)

Every vector below was verified identically across **ARMv9.2 HW Silicon**, **Pure-Omega Scalar SW (`om-sw-crypto`)**, and **Python 3.12 stdlib / independent oracle**:

- **NIST FIPS 180-4 SHA-256:**
  - `""`: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
  - `"abc"`: `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`
  - 56-byte B.2 (`"abcdbcde...nopq"`): `248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1`
  - `1,000,000 × 'a'` (B.3): `cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0`
- **NIST FIPS 202 SHA3-512:**
  - `""`: `a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26`
  - `"abc"`: `b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0`
  - 72-byte rate boundary (`"abcdefgh...mnop"`): `26e0fb35ddab46e056cc7020ef8db4d1417acdc1b4b2ba83a59fa7905fddb189e8a56a4d251419c612343605f87ad351f3e3a4b4bd7faf67c17c6b91fd9110af`
  - `1,000,000 × 'a'`: `3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87`
- **NIST FIPS 197 Appendix C.3 (AES-256 ECB) & NIST SP 800-38A F.5.5 (AES-256-CTR):**
  - FIPS 197 Encrypt: `8ea2b7ca516745bfeafc49904b496089`
  - FIPS 197 Decrypt: `00112233445566778899aabbccddeeff`
  - SP 800-38A 4-block CTR: `601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c52b0930daa23de94ce87017ba2d84988ddfc9c58db67aada613c2dd08457941a6`
- **RFC 3720 Castagnoli CRC32C & IEEE 802.3 CRC32:**
  - `CRC32C("") = 0x00000000`, `CRC32C("123456789") = 0xe3069283`, `32×0x00 = 0x8a9136aa`, `32×0xff = 0x62a8ab43`, `0x00..0x1f = 0x46dd794e`, `0x1f..0x00 = 0x113fdb5c`
  - `CRC32_IEEE("123456789") = 0xcbf43926`

---

## 4. Hardware Security Proofs (`DIT`, `PAC`, `BTI` — Positive + Adversarial Negative Controls)

Raw output of pure-Omega supervisor `taskset -c 18 ./bin/omega-arm9-verify ./bin`:

```text
[PASS] arm9_sha256_hw verify (exit 0)
[PASS] arm9_sha3_hw verify (exit 0)
[PASS] arm9_aes256_hw verify (exit 0)
[PASS] arm9_crc32_hw verify (exit 0)
ENGINE=ARM9_DIT_HW
DIT_BEFORE=0x0000000000000000
DIT_AFTER_SET=0x0000000001000000
DIT_AFTER_CRYPTO=0x0000000001000000
DIT_AFTER_CLEAR=0x0000000000000000
CRYPTO_ZERO_NS=617398
CRYPTO_DENSE_NS=619303
DIT_VERDICT=PASS
[PASS] arm9_dit_hw FEAT_DIT bit 24 verified (exit 0)
ENGINE=ARM9_PAC_BTI_HW
MODE=PAC_OK
RAW_LR=0x0000000000400544
SIGNED_LR=0x0073000000400544
AUTH_LR=0x0000000000400544
PAC_VERDICT=PASS
[PASS] arm9_pac_bti_hw PAC positive (PACIASP/AUTIASP exit 0)
ENGINE=ARM9_PAC_BTI_HW
MODE=PAC_FLIP_1BIT
SIGNED_LR=0x001c0000004005c0
CORRUPTED_LR=0x001c0000004005c1
EXECUTING_AUTIASP_RET=1
[PASS] arm9_pac_bti_hw PAC negative 1-bit flip TRAPPED in silicon (signal=4)
ENGINE=ARM9_PAC_BTI_HW
MODE=BTI_OK
MPROTECT_BTI_RC=0
BTI_VERDICT=PASS
[PASS] arm9_pac_bti_hw BTI positive (PROT_BTI + BTI jc exit 0)
ENGINE=ARM9_PAC_BTI_HW
MODE=BTI_FAIL_NO_PAD
MPROTECT_BTI_RC=0
EXECUTING_BR_TO_NOP=1
[PASS] arm9_pac_bti_hw BTI negative non-pad BR TRAPPED in silicon (signal=4)
OMEGA_ARM9_SILICON_VERIFY=ALL_PASS (9/9 hardware positive+negative proofs)
```

*(Notice that across separate `execve` runs, `SIGNED_LR` carries distinct cryptographic PAC tags — e.g. `0x0073...`, `0x007c...`, `0x001c...`, `0x0040...` — proving Linux kernel `APIAKey` randomization + live Cortex-X925 `PACIASP`/`AUTIASP` hardware authentication.)*

---

## 5. Head-to-Head Throughput Benchmarks (`CPU 18`, 5-Trial Median, 100% Bit-Exact Parity)

Deterministic benchmark buffer: `byte[i] = (i * 131 + 17) & 0xff`. All implementations verified identical final digest / ciphertext fold (`FIRST16`, `LAST16`, `XOR16`) / CRC value on every trial:

| Benchmark | Payload | Bit-Exact Output Proof | HW Median | HW MiB/s | Omega SW Median | Omega SW MiB/s | Python 3.12 Median | Python MiB/s | HW / Omega SW | HW / Python |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **SHA-256** | 64 MiB | `e9664271...71ffdd458` | `26,969,092 ns` | **`2,373.09`** | `189,348,688 ns` | `338.00` | `27,094,885 ns` | `2,362.07` | **`7.02×`** | **`1.00×`** |
| **SHA3-512** | 32 MiB | `c9b21f0d...dbb3c620b` | `63,036,324 ns` | **`507.64`** | `1,027,516,812 ns` | `31.14` | `55,478,295 ns` | `576.80` | **`16.30×`** | `0.88×` |
| **AES-256-CTR** | 64 MiB | `F:1a4b6a6b... L:14eae37f... X:6fec11e8...` | `20,145,006 ns` | **`3,176.97`** | `5,413,404,995 ns` | `11.82` | — | — | **`268.72×`** | — |
| **CRC32C** | 64 MiB | `0x000000009e59b3ee` | `2,507,802 ns` | **`25,520.36`** | `130,117,093 ns` | `491.86` | — | — | **`51.88×`** | — |
| **CRC32 IEEE** | 64 MiB | `0x00000000ea800fb2` | `2,496,250 ns` | **`25,638.46`** | `128,670,950 ns` | `497.39` | `10,908,544 ns` | `5,866.96` | **`51.55×`** | **`4.37×`** |

Full structured JSON artifact: [`docs/evidence/results.json`](results.json).
