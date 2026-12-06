# PRINCIPIA — independent adversarial audit of the Yang–Mills mass-gap programme

Independent research branch. Adds this directory only; no existing file in the repository is
modified.

## Bottom line

* **Not established:** a continuum mass gap, or any SU(3) lattice gap beyond `β ≤ 0.451`.
* **Confirmed:** Paper #392 is a genuine unconditional theorem (full gauge-invariant slice Hilbert
  space, uniform in volume, `β ≤ 0.451`).
* **One-step contraction carries no gap information.** Paper #404 itself restricts its `β = 0.5`
  contraction to the single-plaquette channel. This work shows how little that channel constrains:
  a one-step ratio bounds the mass from *above* only. Lean proves the scalar spectral-data
  statements (exact for one step; ε-close at all times), Omega certifies the 0.598 → 0.99 instance
  in exact integers, and gauge-theory examples realize it: one-step ratio `10⁻⁴` with full-space
  contraction constant 0.999988 (`Z_3`, deconfined side), or a massless theory (free photon).
* **Found:** #404's contraction theorem is conditional on a `FeasibleSysB` that is never
  constructed, and its hypotheses mix the free box and the torus; #414's recursion is not linked
  to the blocked Wilson measure; #415/#417 are low-statistics numerics with arithmetic-only Lean
  content.
* **New, proved (Lean):** dense all-time decay ⇒ `‖T‖ ≤ q` with constants dropping out (operator
  level); finite-size pair and block criteria for the gap of a sum of orthogonal projections
  (abstract; their application to the heat-bath generator is argued in prose, not formalized).
* **Own hypothesis, refuted:** the shortcut "zero boundary field is the worst case", which would
  have given the SU(3) criterion `18·u₃(β) < 1` (`β < 0.9289`), holds numerically for U(1) and
  SU(2) but **fails for SU(3)**: admissible central fields raise the pair correlation by up to
  36%, because SU(3) has a cubic invariant (`E[(Re tr U)³] = 1/4`). The pair criterion cannot
  certify anything beyond `β ≈ 0.71`.
* **Non-central boundary fields searched (Monte Carlo, exploratory):** among the configurations
  visited, nothing worse than the best scalar/central one was found. One effect is established by
  deterministic quadrature of a lower bound: for β > 0.65 the worst *real* scalar field is an
  interior, non-central one, which lowers the smallest coupling with an exhibited violating field
  from β = 0.7113 to 0.7090. Apparent 1–3% gains from long hill-climbs were fits to the search
  sample; on independent samples none exceeded the scalar optimum. Zero field is not the worst
  boundary and lies below every random boundary drawn. The search is weak (random-start climbs
  did not reach the known maximum) and is not a bound: whether the criterion holds on
  `0.451 < β < 0.709` remains open.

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

```bash
python3 su3_noncentral_field.py scalar
```

```bash
python3 su3_noncentral_field.py refine 0.70 480 3 2
```

Full list and expected outputs: `EXPERIMENT-RESULTS.md`.

## Status vocabulary

PROPOSED: stated, not tested. IMPLEMENTED: written, not run. EXERCISED: run here, output recorded
in a receipt. QUALIFIED: exercised, with negative controls and an axiom/hash audit, reproducible
from the commands given. FAIL: tested and found false. NOT_RUN: not executed. Nothing here is
MERGED or DEPLOYED, and nothing has been reproduced by a second party.

## Evidence tiers

Lean = proof of the stated theorem in its stated model. Omega = exact integer certificate.
Wolfram = independent recomputation. Python = exploratory, never verification. No GPU was
available; no GPU result is reported.

## Independent review

After the first push, a separate reviewing agent (read-only, no access to the authoring context)
checked every quoted number against the receipts, every named Lean theorem against its
statement, the prose arguments, and three upstream theorems against their source. It reported 17
findings. All were applied: among them the refutation of the zero-field hypothesis (found
independently by the reviewer and by the author, with agreeing numbers: `18ρ = 0.985` at
β = 0.70 and `1.012` at β = 0.72), a misstated block-criterion hypothesis, a vacuous negative
control (replaced), several overclaims, and a too-harsh reading of Paper #404, which is candid
about its own scope. A second such review covered the non-central field search (E10): numbers,
hashes and code were confirmed, and 14 findings were applied — three statements the receipts
contradicted (among them "zero field is near the minimum" and "the worst scalar field is interior"
without the restriction to real fields) and several places where a weak Monte Carlo search was
worded like a bound. These are internal reviews by an agent, **not** second-party reproductions.

## Limits

Publication to Interplane (the canonical forge) was not possible from this session: NOT_RUN.
This branch exists on the GitHub mirror only. No second-party reproduction has been done.
