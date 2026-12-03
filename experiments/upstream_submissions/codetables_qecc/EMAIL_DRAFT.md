# Email Draft for `codetables.de` (Markus Grassl)

- **To:** `codes@codetables.de`
- **From:** `M. Drake Stapleton <drake@aienos.com>`
- **Subject:** `162 New Binary Quantum Stabilizer Code Lower Bounds (d = 5..10, including [[252, 192, 10]]_2 & [[189, 131, 10]]_2)`
- **Attachment:** `stapleton-codetables-qecc-2026-12.tar.gz`

---

Dear Prof. Grassl,

I am writing to submit **14 explicit Hermitian self-orthogonal quasi-cyclic $\mathbb{F}_4$-linear codes** whose induced binary quantum stabilizer codes (together with standard subcode and qubit-extension propagation) strictly improve **162 entries** of the live December 2026 `codetables.de` binary quantum code tables across distances $d = 5, 6, 7, 8, 9, 10$:

- **$d = 10$ (32 beaten entries, $9 \to 10$):**
  - `[[252, 192, 10]]_2` ($4 \times 63$ quasi-cyclic $[252, 30]_4$, Paper #275, `https://doi.org/10.5281/zenodo.24787920`) — 12 entries across $n \in \{252, 253\}, k \in [187, 192]$.
  - `[[189, 131, 10]]_2` ($3 \times 63$ quasi-cyclic $[189, 29]_4$, Paper #263, `https://doi.org/10.5281/zenodo.24773141`) — 20 entries across $n \in [189, 193]$.
- **$d = 9$ (91 beaten entries, $8 \to 9$):**
  - `[[189, 137, 9]]_2` ($3 \times 63$ quasi-cyclic $[189, 26]_4$, Paper #198, `https://doi.org/10.5281/zenodo.24768942`) — 22 entries across $n \in [189, 195]$.
  - `[[210, 158, 9]]_2` ($10 \times 21$ quasi-cyclic $[210, 26]_4$, Paper #198, `https://doi.org/10.5281/zenodo.24768942`) — 34 entries across $n \in [210, 217]$.
  - `[[231, 177, 9]]_2` ($11 \times 21$ quasi-cyclic $[231, 27]_4$, Paper #198, `https://doi.org/10.5281/zenodo.24768942`) — 27 entries across $n \in [231, 237]$.
  - `[[252, 198, 9]]_2` ($4 \times 63$ quasi-cyclic $[252, 27]_4$, Paper #188, `https://doi.org/10.5281/zenodo.24767806`) — 8 entries across $n \in \{252, 253\}$.
- **$d = 8$ (9 beaten entries, $7 \to 8$):**
  - `[[231, 183, 8]]_2` ($11 \times 21$ quasi-cyclic $[231, 24]_4$, Paper #171, `https://doi.org/10.5281/zenodo.24766421`) — 1 entry.
  - `[[245, 197, 8]]_2` ($7 \times 35$ quasi-cyclic $[245, 24]_4$, Paper #182, `https://doi.org/10.5281/zenodo.24767422`) — 4 entries across $n \in \{245, 246\}$.
  - `[[252, 204, 8]]_2` ($4 \times 63$ quasi-cyclic $[252, 24]_4$, Paper #167, `https://doi.org/10.5281/zenodo.24766202`) — 4 entries across $n \in \{252, 253\}$.
- **$d = 7$ (11 beaten entries, $6 \to 7$):**
  - `[[248, 208, 7]]_2` ($8 \times 31$ quasi-cyclic $[248, 20]_4$, Paper #166, `https://doi.org/10.5281/zenodo.24766181`) — 7 entries across $n \in [248, 251]$.
  - `[[252, 210, 7]]_2` ($4 \times 63$ quasi-cyclic $[252, 21]_4$, Paper #157, `https://doi.org/10.5281/zenodo.24765817`) — 4 entries across $n \in \{252, 253\}$.
- **$d = 6$ (14 beaten entries, $5 \to 6$):**
  - `[[248, 216, 6]]_2` ($8 \times 31$ quasi-cyclic $[248, 16]_4$, Paper #161, `https://doi.org/10.5281/zenodo.24766040`) — 8 entries across $n \in [248, 251]$.
  - `[[252, 220, 6]]_2` ($4 \times 63$ quasi-cyclic $[252, 16]_4$, Paper #160, `https://doi.org/10.5281/zenodo.24766063`) — 6 entries across $n \in \{252, 253\}$.
- **$d = 5$ (5 beaten entries, $4 \to 5$):**
  - `[[252, 228, 5]]_2` ($4 \times 63$ quasi-cyclic $[252, 12]_4$, Paper #154, `https://doi.org/10.5281/zenodo.24765445`) — 5 entries across $n \in \{252, 253\}$.

The attached archive (`stapleton-codetables-qecc-2026-12.tar.gz`) contains:
1. `matrices/H_*_GF4.txt`: Clean ASCII $\mathbb{F}_4$ parity-check matrices (`0=0, 1=1, 2=w, 3=w^2`).
2. `matrices/S_*_Pauli.txt`: Equivalent binary Pauli stabilizer generators (`I, X, Z, Y`, $2r = n - k$ rows).
3. `verify_all_14_root_qecc.m`: A self-contained MAGMA script constructing all 14 codes over `GF(4)` and checking exact rank, Hermitian self-orthogonality ($H H^\dagger = 0$), and $m$-cyclic block-shift invariance (with ready-to-uncomment `MinimumWeight(HermitianDual(C))` calls).
4. `CODETABLES_CLEANROOM_VERIFY.log`: Clean-room exact $\mathbb{F}_4$ verification transcript (14/14 PASS).
5. `beaten_162_codetables.csv` and `BEATEN_162_TABLE.md`: Complete table of all 162 deduplicated `(n, k)` improvements and their Zenodo DOIs.

Each root code's exact minimum distance was exhaustively certified via cyclic-orbit anchor-disjoint meet-in-the-middle syndrome verification together with Lean 4 formal proofs (zero `sorry`, zero `native_decide`) archived under the Zenodo DOIs above.

Best regards,

M. Drake Stapleton
ORCID: 0009-0002-6890-7111
drake@aienos.com
https://github.com/drakestapleton/omega-principia
