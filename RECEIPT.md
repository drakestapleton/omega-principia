# Omega Principia (`omega-principia`) Auditable Verification Receipt (`2026-11-29`)

- **Repository:** `omega-principia` (renamed from `zenodo`; canonical Interplane `spark:git/omega-principia.git`, GitHub mirror `https://github.com/drakestapleton/omega-principia`)
- **Purity Compliance:** `100%` pure seeded `OM-2` across all runtime/collider/translator/gatekeeper binaries, zero `gcc`, zero `.c`/`.h`, zero `libc`, zero Python on the runtime path.
- **Paper #1 — Inaugural `OMSC01` (`paper/paper.pdf`, `74 KiB`):**
  - Cross-platform bit-identical `paper/inaugural.omp` (`672 B`, `SHA-256: cee74bb9ed7da869f879522f5d913627be53f84196c97987d5e120d2493611b3`) on Apple Silicon MacBook (`Darwin/arm64`) and DGX Spark (`Linux/aarch64`, pinned `omc` `SHA-256: 28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072`).
  - **Live Zenodo DOI (`v1.0.1`):** **`10.5281/zenodo.24660294`** (`https://zenodo.org/records/24660294`, HTTP 200; v1.0.0 `10.5281/zenodo.24656943`).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.omsc01-proof-carrying-scientific-language` (HTTP 200).
  - **Lean 4.36.0 `proofs/OmsciSoundness.lean`:** `10/10` theorems PASS, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #2 — Independent `VP ≠ VNP` Kernel & Goldilocks Audit (`paper/vpvnp_audit.pdf`, `82 KiB`):**
  - Independently compiled and kernel-verified all **`9,027 / 9,027` Lake jobs** on `anthropics/formal-math/vp-vnp` (`commit db8472ee0fe3ebea21765160a6e3a04f5eaba4c5`, `leanprover/lean4:v4.33.1`), confirming all 5 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with `0` non-`Challenge` `sorry`.
  - Bit-identical `paper/vpvnp_audit.omp` (`672 B`, `SHA-256: 92d21db73ce35afea250096f73e1d5f6b7b65c082a1b69997d1dd314a5eff04c`, `x0=0x4489b7ee5c426ea4`, `root=0xdf2cfb3753cec5c9`) across MacBook and DGX Spark.
  - **Live Zenodo DOI (`v1.0.1`):** **`10.5281/zenodo.24660325`** (`https://zenodo.org/records/24660325`, HTTP 200; v1.0.0 `10.5281/zenodo.24659527`).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.omsc01-vp-vnp-audit` (HTTP 200).
  - **Lean 4.36.0 `proofs/VpVnpAuditControls.lean`:** `8/8` theorems PASS, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #3 — Multi-Scale Silicon Collider $m=2\dots 6$ (`paper/silicon_collider.pdf`, `91 KiB`):**
  - **20-Core Grace ARMv9 (`src/omsci_collider_20core.om`, zero-`execve` `fork`+`cpuset`):** `min_ms=103 ms`, `med9_ms=108 ms`, `max_ms=119 ms`, **`10.34B graphs/s` peak** across all $2^{30} = 1,073,741,824$ directed graphs on $K_6$ (`true=595690180`, `c_deg30=-456`, `c_deg29=+222`, `deg28_orbits=[-209,-84,-84,-84,-120]`).
  - **3-Node Cross-Silicon Capsule Parity:** `paper/silicon_collider.omp` (`672 B`, `SHA-256: 0fc3b463530f516b54014c979224217d046e520163603592db304f1eb9213d24`, `x0=0xc7d57345953775f1`, `root=0xa0bc4d8541f80e39`) bit-identical across MacBook (`1,310 ms`), DGX Spark (`929 ms` 1-core / `103 ms` 20-core), and Raspberry Pi 5 `hub` (`2,769 ms`).
  - **Live Blackwell GB10 `BAR0+0xbb0090` VFIO Reflex Doorbell Anchor:** `MICROKERNEL_SASS_PASS`, `256` live ticks (`min=7,728 ns`, `p50=9,200 ns`, `p99=10,832 ns`, `fault_st=0x0`), fail-closed `sudo -n dmesg` (`DMESG_LINES=1533`, `XID0=0`, `XID1=0`, `XID_DELTA=0`).
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_collider_checks.md`](receipts/wolfram_collider_checks.md).
  - **Live Zenodo DOI (`v1.0.1`):** **`10.5281/zenodo.24660339`** (`https://zenodo.org/records/24660339`, HTTP 200; v1.0.0 `10.5281/zenodo.24659552`).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.omsc01-2adic-witt-silicon-collider` (HTTP 200).
  - **Lean 4.36.0 `proofs/SiliconCollider.lean`:** `9/9` theorems PASS, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #4 — Trillion-Graph ($2^{42}$) $m=7$ Bilateral Collider & P/NP Witt-Rank Barrier (`paper/pnp_witt_frontier.pdf`, `103 KiB`):**
  - **20-Core Grace ARMv9 Dual-Oracle Sweep (`src/omsci_pnp_m7_20core.om`):** Analytically reduces all $2^{42} = 4,398,046,511,104$ digraphs on $K_7$ by $4,096\times$ via Bilateral Vertex Marginalization onto $2^{30}$ base graphs of $K_6$ (`self_test_bilateral PASS m4=+2 m5=-6 m6=-456`):
    - **Pass 1 (`revlex`):** `c_K7 = -15240`, `active_64blocks = 12,958,319 / 16,777,216`, `time_ms = 1,644 ms`, `2.675 T graphs/s`.
    - **Pass 2 (`vertex_cycled`, $v \mapsto v+2 \bmod 6$):** `c_K7 = -15240`, `active_64blocks = 12,958,319 / 16,777,216`, `time_ms = 1,239 ms`, **`3.548 T graphs/s`**.
    - **Dual-Oracle Parity:** `PASS` (`revlex == vertex_cycled`), discovering `c_{K_7} = -15240 = -(2^7 - 1) * 5! = -127 * 5!` (Mersenne prime $M_7 = 127$) and empirical 2-adic valuation invariance $\nu_2(c_{K_m}) = (0,0,1,1,3,3) = \nu_2((m-2)!)$ for $m=2\dots 7$.
  - **2-Node Cross-Silicon Capsule Parity:** `paper/pnp_witt_frontier.omp` (`672 B`, `SHA-256: 9c543215eba9cfe2af064df2d63c926ce6cd211766229a144e688e8848001304`, `x0=0x23cddc8d2d75d68b`, `root=0x70335a301cc55451`) bit-identical across MacBook and DGX Spark.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_pnp_frontier_checks.md`](receipts/wolfram_pnp_frontier_checks.md).
  - **Live Zenodo DOI (`v1.0.1`):** **`10.5281/zenodo.24660348`** (`https://zenodo.org/records/24660348`, HTTP 200; v1.0.0 `10.5281/zenodo.24660102`).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.omsc01-m7-trillion-graph-pnp-witt-barrier` (HTTP 200).
  - **Lean 4.36.0 `proofs/PnpWittBarrier.lean`:** `11/11` theorems PASS, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted (explicitly establishing why $\mathrm{P}$ vs. $\mathrm{NP}$ remains open under top-degree / bounded-corank 2-adic Witt invariants).
- **Paper #5 — 72-Quadrillion-Graph ($2^{56}$) $m=8$ Burnside-Orbit + Bilateral Collider, Connected Witt Cumulants & $\mathrm{NL}$ Strong-Connectivity Obstruction (`paper/pnp_quadrillion_cumulant.pdf`, `100 KiB`):**
  - **20-Core Grace ARMv9 Dual-Oracle Sweep (`src/omsci_pnp_m8_20core.om`):** Eliminates vertex $7$ ($16,384\times$) via Bilateral Vertex Marginalization, factors vertex $6$ ($4,096\times$) via Held–Karp path-split + 64-lane Rademacher bit-packing, and compresses all $2^{30}$ $K_6$ cores via a 128-MiB $S_6 \times \mathbb{Z}_2$ bitmap sieve (`15.08 s`, `orbits=778084`, `sum_sizes=1073741824`):
    - **Startup Self-Tests:** `m=5 (-6, 13 orbits)`, `m=6 (-456, 144 orbits)`, `m=7 (-15240, 5158 orbits)` all PASS.
    - **Pass 1 (`canon`):** `c_{E(K_8)} = +487920`, `time_ms = 7,748 ms`, `9.300 Qgraphs/s`.
    - **Pass 2 (`sym999` permuted+transposed):** `c_{E(K_8)} = +487920`, `time_ms = 7,565 ms`, **`9.525 Qgraphs/s`**.
    - **Dual-Oracle Parity:** `PASS` across all `72,057,594,037,927,936` digraphs, discovering `c_{E(K_8)} = 2^4 * 3 * 5 * 19 * 107` (3-adic break: `6! ∤ c_{E(K_8)}`, `487920/720 = 2033/3`; 2-adic factorial valuation invariance $\nu_2(c_{E(K_m)}) = (0,0,1,1,3,3,4) = \nu_2((m-2)!)$ survives through $m=8$).
  - **2-Node Cross-Silicon Capsule Parity:** `paper/pnp_quadrillion_cumulant.omp` (`672 B`, `SHA-256: a89369e31bfa493dbbe25654d8541beb8e3d057892666f12e7747fef36a3b584`, `x0=0xf150982d767d4726`, `root=0xb7e9d1ebc8a5626f`) bit-identical across MacBook and DGX Spark.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_pnp_m8_cumulant_checks.md`](receipts/wolfram_pnp_m8_cumulant_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24661375`** (`https://zenodo.org/records/24661375`, HTTP 200).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.omsc01-m8-quadrillion-graph-cumulant-nl-obstruction` (HTTP 200).
  - **Lean 4.36.0 `proofs/PnpCumulantObstr.lean`:** `11/11` theorems PASS, `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.

- **Paper #6 — Flagship Unified *Omega Principia* Monograph (`paper/omega_principia.pdf`, `129 KiB`, `0` Overfull `\hbox`):**
  - **Pillar I (Ultrametric 2-Adic Multi-Cycle Defect Law):** Verifies $c_{E(K_m)}(\mathrm{HC}_m^{\lor}) = (-1)^m(m-2)! + \Delta_m$ across $m=2\dots 8$ ($\Delta_6 = -480 = -2^5\cdot 3\cdot 5$, $\Delta_7 = -15120 = -2^4\cdot 3^3\cdot 5\cdot 7$, $\Delta_8 = +487200 = +2^5\cdot 3\cdot 5^2\cdot 7\cdot 29$), proving $\nu_2(\Delta_m) = (5,4,5) > (3,3,4) = \nu_2((m-2)!)$ strictly and locking $\nu_2(c_{E(K_m)}) = \nu_2((m-2)!)$ via the non-Archimedean ultrametric perturbation law.
  - **Pillar II (Digon Renormalization & Nilpotent Zeon Memory):** Exhaustive pure-`OM-2` + Wolfram sweeps over all `1,024` mutual-digon digraphs of $K_4$ (`SC_4` defects `= 0`, `HC_4` defects `= 109 = 78 FP + 31 FN`) and all `262,144` mutual-digon digraphs of $K_5$ (`SC_5` defects `= 0`, `HC_5` defects `= 25,905 = 13,932 FP + 11,973 FN`), plus minimal 5-edge witness $G_{779}$ (`tr(A^4)=2`, `SC_4=true`, `HC_3(G/{0,1})=true` vs. Nilpotent Zeon top blade $= 0$).
  - **Pillar III (Parity-Even Helical Vector Holonomy):** Refutes scale-tunable `(16,21) -> 185` coincidence and proves mirror-even Rytov–Vladimirskii–Berry visibility for equal-length `(+16,+16)` vs. `(+16,-16)` helices ($\Delta L = 0$ identically), predicting complete extinction $V=0$ at $\cos\theta_0 = 127/128$ ($R/Z = \sqrt{255}/(4064\pi)$) and full Berry revival with $\pi$ flip at $\cos\theta_1^{\text{rev}} = 63/64$ ($R/Z = \sqrt{127}/(2016\pi)$).
  - **3-Node Cross-Silicon Capsule Parity:** `paper/omega_principia.omp` (`672 B`, `SHA-256: 8cbd88502ccadc589f9e87db0d66e5c3669286360955f31bb0d32a4264e9ba12`, `x0=0x85b49db5bc51dce9`, `root=0xca1850eba0035f9d`) bit-identical across Apple Silicon MacBook (`Darwin/arm64`), DGX Spark (`Linux/aarch64` ARMv9 Grace), and Raspberry Pi 5 `hub` (`Linux/aarch64` Cortex-A76).
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_omega_principia_checks.md`](receipts/wolfram_omega_principia_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24662270`** (`https://zenodo.org/records/24662270`, HTTP 200).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.2611-omega-principia-ultrametric-zeon-holonomy` (HTTP 200).
  - **Lean 4.36.0 `proofs/OmegaPrincipia.lean`:** `14/14` theorems PASS (`63/63` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `4/4` broken-model controls refuted.
- **Paper #7 — *The Continuation-Equivalence Law* (`paper/continuation_collider.pdf`, `125 KiB`, `0` Overfull `\hbox`):**
  - **20-Core Grace ARMv9 Billion-Integer Sieve (`src/omsci_continuations_20core.om`):** Dual-oracle verified (`seg262k == seg131k`) across `1,000,000,000` integers in `3,232 ms` (`309.4M int/s`), catching Chebyshev `p1=26861` (`1473 > 1472`), Pólya `N0=906150257` (`L=+1`), `L_max=+829` at `906316571`, `L(10^9)=-25216`.
  - **Portable Collider (`src/omsci_continuations.om`):** Verifies `MDC1..MDC5`, live $\mathbb{F}_p$/$\mathbb{F}_2$ Gaussian elimination on $H_2\dots H_5$ giving `(2,6,20,70)` vs. `(2,4,8,16)`, $Q_8$ 32,768-state 3D cube (`17408/15360` vs. `32768`), Collatz $2^{16}=65536$ bijection, and Bennett CNOT bijection.
  - **3-Node Cross-Silicon Capsule Parity:** `paper/continuation_collider.omp` (`672 B`, `SHA-256: d94d8fa12b29938a48edf01727e4be4ff50c8b24e30b58128b093353f568cdbe`, `x0=0xcdaf2be0d7daae06`, `root=0xe62e296157f7a032`) bit-identical across MacBook, DGX Spark, and Pi 5 `hub`.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_continuation_collider_checks.md`](receipts/wolfram_continuation_collider_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24662814`** (`https://zenodo.org/records/24662814`, HTTP 200).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.2611-omega-principia-continuation-equivalence-collider` (HTTP 200).
  - **Lean 4.36.0 `proofs/ContinuationCollider.lean`:** `17/17` theorems PASS (`80/80` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #8 — *Zero-C, Zero-OpenSSL, Zero-Nginx Pure-Omega TLS 1.3 & L4 SNI Production Edge on Raspberry Pi 5* (`paper/zero_c_edge_tls13.pdf`, `70 KiB`, `0` Overfull `\hbox`):**
  - **Hardware Receipts (`omega-edge` `e48f29c`):** `581 KiB` total static ELFs (`omega-sni` `28 KiB`, `omega-edge-v3-opt` `414 KiB`, `omega-tunnel` `135.6 KiB`); Pi 5 120s stepped TLS 1.3 soak (`2026-11-27`, `397,513` requests, `0` errors): `3,312.6 RPS` (`182.3 MB/s`, `290.5 ms` p99, `12.96 MiB` RAM) vs. `nginx 1.28.3` (`2,442.0 RPS`, `665.5 ms` p99, `58.77 MiB` RAM); cold HS `C=1` `118.8` vs. `292.5 RPS` (OpenSSL ARMv8 ASM leads); `33/33` security checks PASS.
  - **3-Node Cross-Silicon Capsule Parity:** `paper/zero_c_edge_tls13.omp` (`672 B`, `SHA-256: be989dd9872734ba0a2746d251e1929b33c358acd49189123934149095883c79`, `x0=0x1fc570835bdbfc2d`) bit-identical across MacBook, DGX Spark, and Pi 5 `hub`.
  - **Live Zenodo DOI:** **`10.5281/zenodo.24662928`** (`https://zenodo.org/records/24662928`, HTTP 200).
  - **Live alphaXiv:** `https://www.alphaxiv.org/abs/2611.2611-omega-principia-zero-c-tls13-pi5-edge` (HTTP 200).
  - **Lean 4.36.0 `proofs/ZeroCEdgeTls.lean`:** `10/10` theorems PASS (`90/90` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #9 — *Driverless Userspace ARM SMMUv3/VFIO Blackwell GB10 Direct-BAR0 & Zero-NVRAM ACPI IORT Unlock* (`paper/driverless_smmu_vfio_gb10.pdf`, `55 KiB`, `0` Overfull `\hbox`):**
  - **Hardware Receipts (`omega-gpu-vfio` `324d033b`):** `40,504 B` across 3 static ELFs (`omega-iort-audit` `8,572 B`, `omega-iort-patch` `8,312 B`, `omega-vfio-probe` `23,620 B`); early-initrd ACPI IORT patch (`RMR_NODE idx=50`, `flags=0x10->0x11`, `OEM Rev=0->1`, `csum -2 mod 256`, zero NVRAM/SPI writes) $\to$ `RUNG1_VFIO_SMMUV3_ATTACH_AND_DMA_PASS` (`BAR0=64 MiB`, `BOOT_0=0x1bb000a1`, `DMA@0xc0000000 rc=0`, reserved `0x08000000 rc=-22`, `XID_DELTA=0`, doorbell `p50=9,200 ns, p99=10,832 ns`); Rungs 2–3 honestly `NOT_RUN`.
  - **3-Node Cross-Silicon Capsule Parity:** `paper/driverless_smmu_vfio_gb10.omp` (`672 B`, `SHA-256: e785f22d23b2b124710c8841cedf5fca4763cc530df581d5b327a3831760e170`, `x0=0xb3f1663b68176627`) bit-identical across MacBook, DGX Spark, and Pi 5 `hub`.
  - **Live Zenodo DOI:** **`10.5281/zenodo.24662936`** (`https://zenodo.org/records/24662936`, HTTP 200; alphaXiv PDF uploaded `pdfId=5dbeb6cf-2d36-422e-8fa0-bb13071e3a88`, pending alphaXiv web draft clear).
  - **Lean 4.36.0 `proofs/DriverlessVfioGb10.lean`:** `10/10` theorems PASS (`100/100` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted.
- **Paper #10 — *Non-English Omegese Autonomous Droids & Zero-Backprop Crystallized Strands (`OLLMSP02`)* (`paper/non_english_om2_droids.pdf`, `53 KiB`, `0` Overfull `\hbox`):**
  - **Hardware Receipts (`omega-droids` `fec16d1` + `omega-telepathy` `ffc927b`):** `216,000` 3-node Spark+Pi5+MacBook wire frames PASS; `< 30 KB` `OLLMSP02` strands with `rc=61` tamper refusal; non-English `6`-trit ($3^6=729$) Omegese internals; TinyStories (`:18097`) excluded; English confined strictly to outer Stage `S9`.
  - **3-Node Cross-Silicon Capsule Parity:** `paper/non_english_om2_droids.omp` (`672 B`, `SHA-256: 8c6bd470fa9c8f2c3a061268864aa1023389e52469b8d5f73c0052926d007a95`, `x0=0xa372b5b4fd32e229`) bit-identical across MacBook, DGX Spark, and Pi 5 `hub`.
  - **Wolfram Cross-Checks (Papers #8–#10):** Persisted in [`receipts/wolfram_retrospective_inventions_checks.md`](receipts/wolfram_retrospective_inventions_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24662944`** (`https://zenodo.org/records/24662944`, HTTP 200; alphaXiv PDF uploaded `pdfId=564db697-acd3-444d-bb2e-3dbab85b42d5`, pending alphaXiv web draft clear).
  - **Lean 4.36.0 `proofs/NonEnglishDroids.lean`:** `10/10` theorems PASS (`110/110` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted (`31/31` cumulative).
- **Paper #11 — *Wave–Particle–Loop Complexity Collisions: Clock-Free Chiral Inference, Photon Shot-Noise Dilution, Factorial Boolean Cut-Holonomy, and the Hypohamiltonian $\mathrm{coNP}$ Obstruction* (`paper/wave_particle_loop.pdf`, `99 KiB`, `0` Overfull `\hbox`):**
  - **20-Opcode Clock-Free Controller & Live Pipe Gate (`src/omsci_clockfree_ctrl.om`, `src/omsci_clockfree_pipe_test.om`):** Fixed 3 pinned-`omc` defects from `clock_free_collider.om` (reserved keyword `field` `error 16`, 16-register pool overflow in `residuals` `error 12`, and `uchar` narrowing overflow `trap 5` on `4294967295`); live binary pipe run PASS (`240 B` verified replies, `rc=0`) and closed-loop cycle `0 -> 1 -> 0` fail-closed PASS (`rc=4`).
  - **Wave–Particle–Loop Silicon Collider (`src/omsci_wave_particle_loop.om`):** Verifies `64/64` Feistel bijections, `7,168/8,192` chiral arrow-of-time transitions (`1,024` `key(mode)=0` reversible pairs), `190` semiprimes (`380/380` forecasts on `step=p` & `step=1`, `380/380` vs. `0/380` factor recovery, `174/190` Pollard-$\rho$ on $c=1$ & `190/190` on $c\in\{1,2,3\}$), exact Boolean Cut-Holonomy rank `(1,2,6,24,120)` vs. $\mathbb{Q}$ `(1,2,6,20,70)` & $\mathbb{F}_2$ `(1,2,4,8,16)` (`maxRect = (1,1,2,6,24)`), and $\mathrm{coNP}$ NO-certificate gap (`SC_4` `2,490/2,490` sink cuts, `4x4` Matching `27,713/27,713` Hall violators vs. hypohamiltonian Petersen $P_{10}$ `0` 10-cycles / `10/10` Hamiltonian 9-vertex deletions).
  - **3-Node Cross-Silicon Capsule Parity:** `paper/wave_particle_loop.omp` (`672 B`, `SHA-256: 8fa76f1db9006950aeaedc9078cd1fc940463aa768731b1bc74f319ebd56fb98`, `x0=0xc0278824fdff7d38`, `root=0x685421d1f94b543d`) bit-identical across Apple Silicon MacBook, DGX Spark, and Raspberry Pi 5 `hub`.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_wave_particle_loop_checks.md`](receipts/wolfram_wave_particle_loop_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24664692`** (`https://zenodo.org/records/24664692`, HTTP 200; alphaXiv pending web draft clear `01a22919-5059-7aa7-b37a-2fe0e00907d5`).
  - **Lean 4.36.0 `proofs/WaveParticleLoop.lean`:** `14/14` theorems PASS (`124/124` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `4/4` broken-model controls refuted (`35/35` cumulative).
- **Paper #12 — *Bell Correlation Compression, C-Bootstrap ELF Forensics, Marginal-Shuffle Expansion, and the PR-Box Complexity Firewall* (`paper/bell_compression_collider.pdf`, `82 KiB`, `0` Overfull `\hbox`):**
  - **C-Bootstrap ELF Forensics & 3-Node Native Execution (`src/omsci_bell_compression.om`):** Shipped C-bootstrapped `bell_compression_spark` (`7,724 B`) silently fails on live DGX Spark ARM64 Linux (`strace`: `read(0, NULL, 0) = 0; exit(0)`, `0` stdout bytes). Native pure-`OM-2` seeded `omc` compilation reproduces exact 12-line outputs bit-for-bit across MacBook, DGX Spark, and Raspberry Pi 5 `hub` (`Mode 0: 8193/8708/8194 B`, `Mode 1: 8193/6145/7531 B`, `Mode 2: 8193/7920/7003 B`, $S=+2.8187$).
  - **Live Blind `Mode 3` External Pipes (`src/omsci_bell_collider.om`):** Seed-`822781` within-cell Bob shuffle preserves per-cell marginals identically yet collapses $S = -0.0526$ (`wins = 4104,4108,3985,3972`) and expands frozen `V=255` angle archive to `8,738 B` (`copy = 8,713 B`); super-quantum $S=4$ PR-box hits exact `6,146 B` floor (`copy = 7,530 B`, `32,768/32,768` wins) vs. classical LHV `7,554 B` mean floor.
  - **3-Node Cross-Silicon Capsule Parity:** `paper/bell_compression_collider.omp` (`672 B`, `SHA-256: 5dd1384feb30192e586d57a07e9c39dc6e58f5a4cef5f8d9c1a835804f683e87`, `x0=0xf378d3266671c854`, `root=0x5e7f49d9593d136b`) bit-identical across Apple Silicon MacBook, DGX Spark, and Raspberry Pi 5 `hub`.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_bell_compression_checks.md`](receipts/wolfram_bell_compression_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24665066`** (`https://zenodo.org/records/24665066`, HTTP 200; alphaXiv pending web draft clear `01a22919-5059-7aa7-b37a-2fe0e00907d5`).
  - **Lean 4.36.0 `proofs/BellCompression.lean`:** `12/12` theorems PASS (`136/136` cumulative), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `4/4` broken-model controls refuted (`39/39` cumulative).
- **Paper #13 — *From Clock-Free Observations to Predictive Compression: A 10-Layer Pure-Omega Epistemic Collider on Blackwell GB10 and Grace ARM64* (`paper/clockfree_layers.pdf`, `85 KiB`, `0` Overfull `\hbox`):**
  - **10-Layer Blind Epistemic Ladder (`experiments/clock_free_layers/`, `21/21` SHA-256 freeze seals, `159/159` `SHA256SUMS.txt`):** Live physical Blackwell GB10 `sm_121` SASS via `irsm121` + `/tmp/omega_vfio_kern.shm` (`MICROKERNEL_SASS_PASS`, `XID_DELTA=0`, `fault=0x0`, `bwhz=0 hazards`, `56` launches, `263/263` host-matched steps, mutant caught `3/8`); Layer 1 chiral ambiguity `{f_B, f_B_inv}` differing on `512/512` states; Layer 2 `279/279` + `28/28` (`10/10` FIFO extensions, `0` 4-cycle); Layers 3–4 live Spark Grace cores `2,3,4` (`r_BA=0.656869`, `0.622%` med rel err = `67.9x` better than fixed; B-contended end-to-end cancels `0.070%`); Layer 5 Cristian intervals (`4/4` covered, `2/2` widened, blind `+250`-tick jump caught at `exch_id=10`); Layers 6–7 (`1.0000` P/R, `5/5` dimension recovery); Layers 8–9 (`56/56`, `42/42` `N07` exact, `96/96` fault isolation); Layer 10 MDL generative compression (`36 B = 288 b` model, `0/129,024` bit errors, `4,112 b` = `31.38x` vs. payload and `32.30x` vs. `raw_trace`, vs. `gzip -9` `133,160 b`).
  - **3-Node Cross-Silicon Capsule Parity:** `paper/clockfree_layers.omp` (`672 B`, `SHA-256: 37d3ce5c011982cbba638fff7ea09198d435b6db602f1acc146c46467570515f`, `x0=0x875a08c24b0ffc98`) bit-identical across Apple Silicon MacBook, DGX Spark, and Raspberry Pi 5 `hub`.
  - **Wolfram Cross-Checks:** Persisted in [`receipts/wolfram_clockfree_layers_checks.md`](receipts/wolfram_clockfree_layers_checks.md).
  - **Live Zenodo DOI:** **`10.5281/zenodo.24665071`** (`https://zenodo.org/records/24665071`, HTTP 200; alphaXiv pending web draft clear `01a22919-5059-7aa7-b37a-2fe0e00907d5`).
  - **Lean 4.36.0 `proofs/ClockFreeLayers.lean`:** `12/12` theorems PASS (`148/148` suite total), `0 sorry`, `0 native_decide`, `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model controls refuted (`42/42` suite total).
- **The Library of Liberty (`src/omsci_library_gen.om`, `docs/index.html`, `https://www.aienos.com/library/`, `https://interplane.io/library/`):**
  - Pure seeded `OM-2` fail-closed generator verifying all 13 `672 B` `.omp` capsules (Goldilocks `omh08_x0` + 10-stage digest chain, `library_neg_ctrl_tampered_capsule PASS rc=61 bytes_emitted=0`) before emitting HTML/CSS/JSON.

```yaml
audit_metadata:
  workload_scope: MICROKERNEL_SASS_PASS
  xid_delta: 0
  lean_files_passed: 13
  lean_files_total: 13
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (6 core runtime controls rc=61..66 + publish/library tamper rc=61 + zenodo/alphaxiv rc=67 + clockfree closed-loop rc=4 + bell mode3 shuffle/prbox + 13 paper engines + 42 Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_broken_skip_redteam_admits_zero_controls", refuted: true }
    - { name: "neg_ctrl_broken_lean_gate_admits_sorry", refuted: true }
    - { name: "neg_ctrl_broken_live_doi_skips_flag", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_sorry", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_custom_axiom", refuted: true }
    - { name: "neg_ctrl_broken_audit_admits_vacuous_statement", refuted: true }
    - { name: "neg_ctrl_mod2_projection_misses_m6_top", refuted: true }
    - { name: "neg_ctrl_unshielded_functional_hits_natural_proofs", refuted: true }
    - { name: "neg_ctrl_naive_extrapolation_fails_m6", refuted: true }
    - { name: "neg_ctrl_even_witt_bound_refuted", refuted: true }
    - { name: "neg_ctrl_odd_witt_bound_refuted", refuted: true }
    - { name: "neg_ctrl_unsigned_marginalization_fails", refuted: true }
    - { name: "neg_ctrl_cumulant_zero_refuted_by_maj3_in_P", refuted: true }
    - { name: "neg_ctrl_raw_witt_nonzero_on_disjoint_product", refuted: true }
    - { name: "neg_ctrl_broken_orbit_size_sum_mismatch", refuted: true }
    - { name: "neg_ctrl_scalar_optics_misses_counter_winding_extinction", refuted: true }
    - { name: "neg_ctrl_scale_coincidence_185_not_topological", refuted: true }
    - { name: "neg_ctrl_archimedean_magnitude_misleads_at_m8", refuted: true }
    - { name: "neg_ctrl_naive_digon_contraction_fails_hc4", refuted: true }
    - { name: "neg_ctrl_irreversible_reset_not_injective", refuted: true }
    - { name: "neg_ctrl_naive_q8_cube_bianchi_fails", refuted: true }
    - { name: "neg_ctrl_polya_906150257_and_2d_vs_3d_strain", refuted: true }
    - { name: "neg_ctrl_leaf_only_nofollow_admits_intermediate_symlink", refuted: true }
    - { name: "neg_ctrl_floor_div_stride_underflows_to_one", refuted: true }
    - { name: "neg_ctrl_broken_400_on_idle_poisons_pool", refuted: true }
    - { name: "neg_ctrl_stock_iort_0x10_blocks_vfio", refuted: true }
    - { name: "neg_ctrl_reserved_iova_0x08000000_rejected", refuted: true }
    - { name: "neg_ctrl_uncompensated_acpi_patch_breaks_checksum", refuted: true }
    - { name: "neg_ctrl_prompt_guardrail_leaks_unsealed_prose", refuted: true }
    - { name: "neg_ctrl_1bit_strand_flip_refused", refuted: true }
    - { name: "neg_ctrl_tinystories_port_excluded_from_droids", refuted: true }
    - { name: "neg_ctrl_unit_step_codec_claims_factoring", refuted: true }
    - { name: "neg_ctrl_unquantized_wave_ignores_photon_floor", refuted: true }
    - { name: "neg_ctrl_closed_causal_loop_and_unlabeled_sends", refuted: true }
    - { name: "neg_ctrl_eq_k_rank_and_petersen_1vertex_trap", refuted: true }
    - { name: "neg_ctrl_shipped_zero_stdout_false_pass", refuted: true }
    - { name: "neg_ctrl_copy_compression_without_chsh_check", refuted: true }
    - { name: "neg_ctrl_frozen_v255_on_shuffled_expands", refuted: true }
    - { name: "neg_ctrl_undersampled_cell_inconclusive", refuted: true }
    - { name: "neg_ctrl_layer1_nonbijective", refuted: true }
    - { name: "neg_ctrl_layer2_cycle_zero_extensions", refuted: true }
    - { name: "neg_ctrl_layer5_symmetric_fails_on_asymmetric", refuted: true }
```
