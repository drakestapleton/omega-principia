# PRINCIPIA — independent adversarial audit of the Yang–Mills mass-gap programme

Independent research branch. Adds this directory only; no existing file in the repository is
modified.

## Bottom line

* **Not established:** a continuum mass gap, or any SU(3) lattice gap beyond `β ≤ 0.451`.
* **Confirmed:** Paper #392 is a genuine unconditional theorem (full gauge-invariant slice Hilbert
  space, uniform in volume, `β ≤ 0.451`).
* **Refuted as an inference:** Paper #404's one-step single-plaquette contraction at `β = 0.5` does
  not bound a mass gap from below. Proved in general (Lean), certified exactly (Omega), and
  realized in gauge theories where the one-step ratio is tiny and the full-space contraction
  constant is 0.999988, or the theory is massless.
* **Found:** #404's headline theorem is a never-instantiated implication; #414's recursion is not
  linked to the blocked Wilson measure; #415/#417 are low-statistics numerics with arithmetic-only
  Lean content.
* **New, proved (Lean):** dense all-time decay ⇒ `‖QTQ‖ ≤ q` with constants dropping out;
  finite-size (pair and block) criteria for the gap of the heat-bath generator; negative controls.
* **Own hypothesis, refuted:** the shortcut "zero boundary field is the worst case", which would
  have given the SU(3) criterion `18·u₃(β) < 1` (`β < 0.9289`), holds numerically for U(1) and
  SU(2) but **fails for SU(3)**: admissible central fields raise the pair correlation by up to
  36%, because SU(3) has a cubic invariant (`E[(Re tr U)³] = 1/4`). The pair criterion cannot
  certify anything beyond `β ≈ 0.71`.

## Documents

| File | Content |
|---|---|
| `ADVERSARIAL-AUDIT.md` | Phase 1: per-paper findings, what each theorem actually states |
| `COUNTEREXAMPLES.md` | Phase 2: hidden slow modes; do Yang–Mills constraints exclude them? |
| `COLLECTIVE-DYNAMICS.md` | Phase 3: flux sectors, electric/magnetic structure, loop equations as a hierarchy |
| `OPERATOR-BRIDGE.md` | Phase 4: route to `‖QTQ‖ ≤ q`; proved links and open links |
| `CONTINUUM-OBSTRUCTIONS.md` | what separates a lattice gap from a continuum mass |
| `EXPERIMENT-RESULTS.md` | Phase 5: every run, command, tool tier, numbers, status |
| `lean/` | Phase 6: three new modules, standalone lake project |
| `experiments/` | Omega certificate and exploratory Python scripts |
| `receipts/` | raw outputs and hashes |

## Reproduce

Lean 4.32.0, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`:

```bash
cd principia-adversarial/lean && lake exe cache get && lake build
```

Seeded Omega certificate (x86_64 Linux; set `OM_TARGET=a64linux` on AArch64):

```bash
OMC=/path/to/omc sh principia-adversarial/experiments/run_omega_cert.sh
```

Exploratory numerics (python3, numpy, scipy), from `principia-adversarial/experiments/`:

```bash
python3 zn_gauge_transfer.py 3 3
```

```bash
python3 u1_free_photon.py
```

```bash
python3 knabe_ising.py table
```

```bash
python3 knabe_u1.py block
```

```bash
python3 su3_link_coeffs.py
```

Full list and expected outputs: `EXPERIMENT-RESULTS.md`.

## Evidence tiers

Lean = proof of the stated theorem in its stated model. Omega = exact integer certificate.
Wolfram = independent recomputation. Python = exploratory, never verification. No GPU was
available; no GPU result is reported.

## Limits

Publication to Interplane (the canonical forge) was not possible from this session: NOT_RUN.
This branch exists on the GitHub mirror only. No second-party reproduction has been done.
