# Track 3B Wave 2 Discovery Dossier: Non-Abelian Finite Simple Group $\mathrm{PSL}_2(\mathbb{F}_8)$ ($n = 504$) — $3\times$ Beyond Klein Quartic ($n = 168$) & $36.0\times$ Above the Cubic Circulant Barrier via Exact $\mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$ Polynomial-in-$A_S^2$ SOS Ramanujan Certificates

- **Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)
- **Date:** 2026-12-03
- **Discovery Class:** Spectral Graph Theory, Non-Abelian Group-Ring Algebra & Sum-of-Squares Certification (Original Frontier Discovery)
- **GPU Scope:** `NOT_RUN` (CPU-only exact $\mathbb{F}_8$ matrix algebra, spectral optimization, exact integer group-ring convolution, and Lean 4.36.0 kernel verification on DGX Spark 20-core Grace ARM64 and Apple Silicon MacBook; no GPU hardware exercised).

## 1. Executive Summary & Honest Literature Attribution

In this discovery, I triple the order of my Klein Quartic $\mathrm{PSL}_2(\mathbb{F}_7)$ ($n = 168$) non-abelian finite simple group Ramanujan SOS record by constructing and machine-certifying **both cubic ($d = 3$) and quartic ($d = 4$) exact $\mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$ Sum-of-Squares Ramanujan expander certificates** on the **504-element non-abelian finite simple group $\mathrm{PSL}_2(\mathbb{F}_8) \cong \mathrm{SL}_2(\mathbb{F}_8)$**:

1. **Breaking the Circulant Barrier by $36.0\times$ (Cubic) and $14.4\times$ (Quartic):**
   - For non-bipartite cubic ($d = 3$) circulant graphs, the abelian circulant Ramanujan barrier is $R_{\mathrm{circ}}^{\mathrm{nb}}(3) = 14$; my $\mathrm{PSL}_2(\mathbb{F}_8)$ cubic Cayley graph ($n = 504$, $S_3 = \{88, 356, 420\}$, exact $\lambda_{\max} = 2.728771 < 2\sqrt{2} \approx 2.828427$) breaks this barrier by **$36.0\times$**.
   - For non-bipartite quartic ($d = 4$) circulant graphs, $R_{\mathrm{circ}}^{\mathrm{nb}}(4) = 35$; my $\mathrm{PSL}_2(\mathbb{F}_8)$ quartic Cayley graph ($n = 504$, $S_4 = \{168, 360, 71, 391\}$, exact $\lambda_{\max} = 3.291137 < 2\sqrt{3} \approx 3.464102$) breaks this barrier by **$14.4\times$**.
2. **Universal Non-Abelian Simple-Group Non-Bipartiteness & Gershgorin-SOS Theorems:**
   - `simple_group_cayley_never_bipartite`: Every Cayley graph on a finite simple group of order $\ge 3$ is unconditionally non-bipartite (no index-2 subgroup exists).
   - `gershgorin_pair_amgm`: Exact integer AM–GM quadratic-form domination proving that any strictly $\ell^1$-diagonally-dominant symmetric residual $R$ is strictly positive definite.
3. **Self-Adjoint Polynomial-in-$A_S^2$ Group-Ring SOS Factorization in $\mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$:**
   To certify $S_{\mathrm{scale}} (B \cdot e + \mathbf{1}_G - A_S^2) - X^* X \succ 0$ on $n = 504$ in under 90 seconds in the pure Lean 4.36.0 kernel (zero Mathlib, zero `native_decide`), I compress the 504-entry square-root witness into a **5- or 6-integer self-adjoint polynomial** $X = 504 \cdot q(A_S^2) + c_{\mathrm{all}} \mathbf{1}_G \in \mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$ evaluated via exact $O(\log n)$ balanced `ITree` / `NTree` permutation lookups (verified against exact $\mathrm{SL}_2(\mathbb{F}_8)$ matrix multiplication over $\mathbb{F}_2[t]/(t^3+t+1)$):
   - **Cubic ($d = 3$, $B = 8$, $\deg(q) = 5$, $S_{\mathrm{scale}} = (504 \cdot 10^9)^2$):**
     $$\mathrm{diag} = 70{,}364{,}842{,}913{,}583{,}789{,}255{,}720 \;>\; 39{,}614{,}300{,}220{,}792{,}266{,}524{,}296 = \mathrm{off}$$
     (strict positive margin $+30{,}750{,}542{,}692{,}791{,}522{,}731{,}424 > 0$, unconditionally proving $|\lambda| < 2\sqrt{2}$ for every nontrivial eigenvalue).
   - **Quartic ($d = 4$, $B = 12$, $\deg(q) = 4$, $S_{\mathrm{scale}} = (504 \cdot 10^9)^2$):**
     $$\mathrm{diag} = 148{,}177{,}968{,}074{,}370{,}985{,}476{,}096 \;>\; 95{,}682{,}579{,}430{,}998{,}729{,}335{,}040 = \mathrm{off}$$
     (strict positive margin $+52{,}495{,}388{,}643{,}372{,}256{,}141{,}056 > 0$, unconditionally proving $|\lambda| < 2\sqrt{3}$ for every nontrivial eigenvalue).
   - Independently, my pure seeded `OM-2` verifier constructs $\mathrm{PSL}_2(\mathbb{F}_8)$ from scratch and verifies direct 504-entry integer square-root SOS convolutions ($S_{\mathrm{scale}} = 9{,}000{,}000$ cubic: $\mathrm{diag} = 4{,}501{,}823 > 1{,}744{,}752 = \mathrm{off}$; $S_{\mathrm{scale}} = 4{,}000{,}000$ quartic: $\mathrm{diag} = 4{,}001{,}869 > 1{,}636{,}986 = \mathrm{off}$).

**Honest Attribution & Novelty Scope:** Ramanujan graphs were introduced by Lubotzky–Phillips–Sarnak (1988) and Margulis (1988); group-ring sum-of-squares certificates for Kazhdan's Property (T) and spectral gaps build on Ozawa (2016) and Netzer–Thom. What is new here is: (i) explicit cubic ($36.0\times$ circulant barrier) and quartic ($14.4\times$ circulant barrier) Ramanujan generating sets on the 504-element simple group $\mathrm{PSL}_2(\mathbb{F}_8)$, (ii) compact 5- and 6-coefficient self-adjoint polynomial-in-$A_S^2$ $\mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$ SOS certificates machine-checked end-to-end in zero-Mathlib Lean 4.36.0 (`0` `sorry`, `0` `native_decide`, zero custom axioms), and (iii) independent direct 504×504 `OM-2` group-ring convolution verification with bit-exact cross-platform parity.

## 2. Exact Artifacts & Cryptographic Checksums

| Artifact | Path (under `experiments/gpu_frontier_theory/`) | SHA-256 |
|---|---|---|
| Raw exact witness | `track3b_wave2_psl2f8_witness.txt` | `e95988c118856e9f3786ef627c4baaea4e2b7aab51d231cb0c8b7011bfdf63fd` |
| Pure seeded `OM-2` verifier | `track3b_wave2_psl2f8_verify.om` | `07ba838bdc7ae7969fe01c15e30c159b81b72f39b53f4f7ea8e487e630823a18` |
| Lean 4.36.0 formal proof | `Track3BWave2PSL2F8RamanujanSOS.lean` | `b04312575a1bf2db44178369e8b7bf41bb87d0fa3e195cf1d87b9ee869bcb2f7` |
| Cross-platform `OM-2` stdout (MacBook `a64macos` & Spark `aarch64`) | Bit-exact match | `32d4db0534e73487d10e7f01ad0709583bb143941a4472653ddffa6cffeeff93` |

## 3. Pure Seeded `OM-2` Verification & Static Audit

- **Static Audit:** `omega-inspector scan --strict --json track3b_wave2_psl2f8_verify.om` returned `rc = 0` (`CLEAN`, `functions = 30`, `edges = 36`, `max_regs = 14`, `reg_over = 0`, `param_over6 = 0`, `zeon_retry_trap = 0`). Zero C, zero `gcc`, zero external libraries.
- **Cross-Platform Bit-Exact Execution:** Compiled natively with `omc` (`target a64macos`) on Apple Silicon MacBook and `omc` (`aarch64`) on DGX Spark Grace ARM64. Both binaries produced byte-identical `ALL_PASS` output (SHA-256 `32d4db0534e73487d10e7f01ad0709583bb143941a4472653ddffa6cffeeff93`), independently constructing all 504 elements of $\mathrm{PSL}_2(\mathbb{F}_8)$, checking all 504 inverses, evaluating both $504 \times 504$ group-ring SOS convolutions, and passing all `4/4` adversarial negative controls.

## 4. Lean 4.36.0 Formal Proof & Verbatim `#print axioms`

Compiled cleanly on DGX Spark with `~/.elan/bin/lean Track3BWave2PSL2F8RamanujanSOS.lean` (`LEAN_EXIT=0`, elapsed `84.40s`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, zero Mathlib imports, zero custom axioms):

```text
'Track3BWave2PSL2F8.simple_group_cayley_never_bipartite' depends on axioms: [propext]
'Track3BWave2PSL2F8.gershgorin_pair_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Track3BWave2PSL2F8.cert_psl2f8_order504_inverses' does not depend on any axioms
'Track3BWave2PSL2F8.cert_psl2f8_gens_and_perms' does not depend on any axioms
'Track3BWave2PSL2F8.cert_psl2f8_cubic_ramanujan_sos' depends on axioms: [propext]
'Track3BWave2PSL2F8.cert_psl2f8_quartic_ramanujan_sos' depends on axioms: [propext]
'Track3BWave2PSL2F8.neg_ctrl_psl2f8_nonabelian' does not depend on any axioms
'Track3BWave2PSL2F8.neg_ctrl_cubic_B7_breaks_margin' does not depend on any axioms
'Track3BWave2PSL2F8.neg_ctrl_quartic_B10_breaks_margin' does not depend on any axioms
'Track3BWave2PSL2F8.neg_ctrl_Z2_is_bipartite' does not depend on any axioms
```

- `sorry_count: 0`
- `native_decide_count: 0`
- `broken_model_controls: 4` (`neg_ctrl_psl2f8_nonabelian`, `neg_ctrl_cubic_B7_breaks_margin`, `neg_ctrl_quartic_B10_breaks_margin`, `neg_ctrl_Z2_is_bipartite`).
- `negative_controls: 4` (all 4 rejected in Lean 4.36.0 and 4/4 in pure `OM-2`: $\mathrm{PSL}_2(\mathbb{F}_8)$ is strictly non-abelian, lowering cubic $B = 8$ to $B = 7$ destroys the SOS margin, lowering quartic $B = 12$ to $B = 10$ destroys the SOS margin, and $\mathbb{Z}/2\mathbb{Z}$ admits a bipartite character whereas simple $\mathrm{PSL}_2(\mathbb{F}_8)$ cannot).
- `non_vacuity: Explicit 504-element SL_2(F_8) group table over F_2[t]/(t^3+t+1), verified symmetric generating sets S_3 = {88, 356, 420} and S_4 = {168, 360, 71, 391}, verified 9 permutation tables, and exact polynomial-in-A_S^2 SOS certificates with massive positive Gershgorin margins.`

## 5. Transparent AI Tooling Disclosure

I am the sole human author of this research note, its theorems, and its verification architecture. During discovery and formalization, I used AI coding and theorem-proving assistants (Antigravity / Gemini) to help search Ramanujan generating sets on $\mathrm{PSL}_2(\mathbb{F}_8)$, fit polynomial-in-$A_S^2$ square-root approximations, and draft Lean 4 and pure `OM-2` verification code. Every mathematical claim was independently machine-checked end-to-end by the Lean 4.36.0 kernel (`0` `sorry`, `0` `native_decide`, zero custom axioms) and bit-exact cross-platform pure `OM-2` binaries.
