# Polymath8b Phase-7 Standalone Verification Packet (`M_{16000,0} > 8`, `H_2 <= 182,468`, `M_{50,1/25} = 4.005404`)

**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Zenodo Archive (Paper #492):** `https://zenodo.org/records/24943288` (`10.5281/zenodo.24943288`)  
**License:** `Apache-2.0 WITH LLVM-exception`

## Quick Verification (Zero External Dependencies)

### 1. Independent Python 3 Exact-Rational / BigInt Verifier (~30 s, stdlib only)
```sh
python3 verify_polymath8b_exact.py
```
Verifies from plain-text witnesses on disk (zero floating-point arithmetic in any certified bound):
- `M_{15500,0} = 7.948321 < 8` (honest sub-8 bracket), `M_{16000,0} = 8.002966 > 8` (`H_2 <= 182,468`), `M_{16200,0} = 8.013850 > 8`
- `M_{50,1/25} = 4.005404 > 4.0043` (`475`-digit exact rational, `H_1 <= H(50) = 246`) & `M_{54,0} = 4.010412 > 4.010` (`507/506`-digit exact rational, `H(54) = 270`)
- `admissible_tuple_k50_H246.txt` (`15` primes checked) & `admissible_primes_k16000_H182468.txt` (`16,000` primes `16001..198469`, `1,862` primes checked, diameter `182,468`)
- 6/6 tamper & ablation negative controls (`NC1..NC6`).

### 2. Standalone Pure Seeded OM-2 Verifier (`omega-inspector scan --strict CLEAN`)
```sh
# On Linux AArch64 (DGX Spark):
omc < verify_polymath8b_phase7.om > /tmp/verify_polymath8b_phase7 && chmod +x /tmp/verify_polymath8b_phase7
/tmp/verify_polymath8b_phase7

# On Apple Silicon macOS:
{ echo "target a64macos"; cat verify_polymath8b_phase7.om; } | omc > /tmp/verify_polymath8b_phase7
chmod +x /tmp/verify_polymath8b_phase7 && codesign -s - -f /tmp/verify_polymath8b_phase7
/tmp/verify_polymath8b_phase7
```
Expected final line: `ALL_PURE_OM2_CHECKS_PASSED=1`, bit-identical stdout SHA-256 `fe47809e899c0ff5a840221b7685f7e109100fe534b647278536e97a6f87b280` across Apple Silicon macOS and DGX Spark Grace AArch64 (`omega-inspector scan --strict CLEAN`, `max_regs=14`, `spill_regs=0`).

## Files Included
- `verify_polymath8b_exact.py` — Independent zero-dependency Python 3 exact-BigInt & `fractions.Fraction` checker
- `verify_polymath8b_phase7.om` — Pure seeded `OM-2` zero-float disk-witness verifier (`omega-inspector scan --strict CLEAN`)
- `witness_m8_k16000.txt` — 300-bin step-function witness (`M_{16000,0} > 8.002966`, SHA-256 `e8f0d5ca...`)
- `witness_m8_k16200.txt` — 300-bin margin witness (`M_{16200,0} > 8.013850`, SHA-256 `e8ae09dc...`)
- `witness_m8_k15500_bracket.txt` — 300-bin honest sub-8 bracket witness (`M_{15500,0} = 7.948321 < 8`)
- `witness_4ch_k50_L1250_e50.txt` — 4-channel `(1, P_2, P_3, P_4)` witness (`M_{50,1/25} = 4.005404`, SHA-256 `be8e45ed...`)
- `witness_4ch_k54_L1000_e0.txt` — 4-channel standard-simplex witness (`M_{54,0} = 4.010412`, SHA-256 `7a474a85...`)
- `admissible_tuple_k50_H246.txt` — Explicit admissible 50-tuple (`H(50) = 246`)
- `admissible_primes_k16000_H182468.txt` — Explicit 16,000 consecutive primes `16001..198469` (`H(16,000) <= 182,468`)
- `ASSUMPTIONS_AND_AUDIT.md` — Exact mathematical specification, literature comparison, and zero-overclaim scope audit
- `EMAIL_DRAFT_TAO_MAYNARD.md` — Ready-to-send solo-author academic note for Terence Tao & James Maynard
- `SHA256SUMS.txt` — Exact checksums for all files in this packet
