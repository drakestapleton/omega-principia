-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/OmegaPnpDebugger.lean -- Formal Lean 4.36.0 Verification for omega-pnp (Paper #17)
-- Zero sorry, zero native_decide, standard core axioms only.

namespace OmegaPnpDebugger

-- ============================================================
-- Pillar 1: 2-Adic Witt Ghosts & XOR/Mod-2 Parity Blindspots
-- ============================================================

def bitAt (m i : Nat) : Nat := (m >>> i) &&& 1

def pop4 (m : Nat) : Nat := bitAt m 0 + bitAt m 1 + bitAt m 2 + bitAt m 3

def xorPairGate (m : Nat) : Int :=
  let a := bitAt m 0 * bitAt m 1
  let b := bitAt m 2 * bitAt m 3
  if a != b then 1 else 0

def sum16 (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum16 g n + g n

def mobiusAt4 (f : Nat → Int) (t : Nat) : Int :=
  sum16 (fun s =>
    if (s &&& t) == s then
      let sgn : Int := if (pop4 (t ^^^ s)) % 2 == 0 then 1 else -1
      sgn * f s
    else 0) 16

theorem thm1_witt_ghost_xor_pair_gate :
    (∀ m : Fin 16,
      xorPairGate m.val =
        (bitAt m.val 0 * bitAt m.val 1 : Int) +
        (bitAt m.val 2 * bitAt m.val 3 : Int) -
        2 * (bitAt m.val 0 * bitAt m.val 1 * bitAt m.val 2 * bitAt m.val 3 : Int)) ∧
    mobiusAt4 xorPairGate 15 = -2 ∧
    mobiusAt4 xorPairGate 15 ≠ 0 ∧
    mobiusAt4 xorPairGate 15 % 2 = 0 := by
  decide

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def bool4Counts : Nat × Nat × Nat :=
  (List.range 9).foldl (fun acc a =>
    (List.range 9).foldl (fun (o, z, g) b =>
      let w := binom 8 a * binom 8 b
      if a == b then (o, z + w, g)
      else if (a + b) % 2 == 1 then (o + w, z, g)
      else (o, z, g + w)) acc) (0, 0, 0)

theorem thm2_bool4_ghost_partition_65536 :
    bool4Counts = (32768, 12870, 19898) ∧
    32768 + 12870 + 19898 = 65536 := by
  decide

-- ============================================================
-- Pillar 2: Connected Witt Cumulant Monolith Splitter
-- ============================================================

def highBit4 (t : Nat) : Nat :=
  if t >= 8 then 8 else if t >= 4 then 4 else if t >= 2 then 2 else 1

def cumulantAux (d : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | fuel + 1, t =>
    if t == 0 then 0
    else
      let hb := highBit4 t
      let subSum := sum16 (fun s =>
        if s > 0 && s < t && (s &&& t) == s && (s &&& hb) != 0 then
          cumulantAux d fuel s * d (t ^^^ s)
        else 0) 16
      d t - subSum

def cumulantAt4 (f : Nat → Int) (t : Nat) : Int :=
  cumulantAux (mobiusAt4 f) 4 t

def fDisj (m : Nat) : Int :=
  let a := if (1 - bitAt m 0) != bitAt m 1 then 1 else 0
  let b := if (1 - bitAt m 2) != bitAt m 3 then 1 else 0
  a * b

def fEnt (m : Nat) : Int :=
  let s := (1 - bitAt m 0) + (1 - bitAt m 1) + (1 - bitAt m 2) + (1 - bitAt m 3)
  if s >= 3 then 1 else 0

def crossNZCount (f : Nat → Int) : Nat :=
  (List.range 16).foldl (fun acc m =>
    if (m &&& 3) != 0 && (m &&& 12) != 0 && cumulantAt4 f m != 0 then acc + 1 else acc) 0

theorem thm3_disjoint_shards_cumulant_zero :
    mobiusAt4 fDisj 15 = 4 ∧
    cumulantAt4 fDisj 15 = 0 ∧
    crossNZCount fDisj = 0 := by
  decide

theorem thm4_entangled_quorum_cumulant_nonzero :
    mobiusAt4 fEnt 15 = -3 ∧
    cumulantAt4 fEnt 15 = -6 ∧
    crossNZCount fEnt = 9 := by
  decide

-- ============================================================
-- Pillar 3: Retry-Digon G_779 vs Nilpotent Zeon Path Memory
-- ============================================================

def hasEdge4 (a0 a1 a2 a3 u v : Nat) : Bool :=
  let au := match u with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
  ((au >>> v) &&& 1) != 0

def traceA4 (a0 a1 a2 a3 : Nat) : Nat :=
  let e := hasEdge4 a0 a1 a2 a3
  let step2 (u w : Nat) : Nat :=
    (if e u 0 && e 0 w then 1 else 0) +
    (if e u 1 && e 1 w then 1 else 0) +
    (if e u 2 && e 2 w then 1 else 0) +
    (if e u 3 && e 3 w then 1 else 0)
  let diag4 (u : Nat) : Nat :=
    step2 u 0 * step2 0 u + step2 u 1 * step2 1 u +
    step2 u 2 * step2 2 u + step2 u 3 * step2 3 u
  diag4 0 + diag4 1 + diag4 2 + diag4 3

def zeonSimpleCycles4 (a0 a1 a2 a3 : Nat) : Nat :=
  let e := hasEdge4 a0 a1 a2 a3
  (if e 0 1 && e 1 2 && e 2 3 && e 3 0 then 1 else 0) +
  (if e 0 1 && e 1 3 && e 3 2 && e 2 0 then 1 else 0) +
  (if e 0 2 && e 2 1 && e 1 3 && e 3 0 then 1 else 0) +
  (if e 0 2 && e 2 3 && e 3 1 && e 1 0 then 1 else 0) +
  (if e 0 3 && e 3 1 && e 1 2 && e 2 0 then 1 else 0) +
  (if e 0 3 && e 3 2 && e 2 1 && e 1 0 then 1 else 0)

def scCheck4 (a0 a1 a2 a3 : Nat) : Bool :=
  let step (r0 r1 r2 r3 : Nat) : Nat × Nat × Nat × Nat :=
    let r0' := (if (r0 &&& 2) != 0 then r0 ||| r1 else r0)
    let r0'' := (if (r0' &&& 4) != 0 then r0' ||| r2 else r0')
    let r0''' := (if (r0'' &&& 8) != 0 then r0'' ||| r3 else r0'')
    let r1' := (if (r1 &&& 1) != 0 then r1 ||| r0 else r1)
    let r1'' := (if (r1' &&& 4) != 0 then r1' ||| r2 else r1')
    let r1''' := (if (r1'' &&& 8) != 0 then r1'' ||| r3 else r1'')
    let r2' := (if (r2 &&& 1) != 0 then r2 ||| r0 else r2)
    let r2'' := (if (r2' &&& 2) != 0 then r2' ||| r1 else r2')
    let r2''' := (if (r2'' &&& 8) != 0 then r2'' ||| r3 else r2'')
    let r3' := (if (r3 &&& 1) != 0 then r3 ||| r0 else r3)
    let r3'' := (if (r3' &&& 2) != 0 then r3' ||| r1 else r3')
    let r3''' := (if (r3'' &&& 4) != 0 then r3'' ||| r2 else r3'')
    (r0''', r1''', r2''', r3''')
  let s1 := step (1 ||| a0) (2 ||| a1) (4 ||| a2) (8 ||| a3)
  let s2 := step s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
  let s3 := step s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
  s3.1 == 15 && s3.2.1 == 15 && s3.2.2.1 == 15 && s3.2.2.2 == 15

def digonQuotient3 (a0 a1 a2 a3 : Nat) : Nat × Nat × Nat :=
  let c0 := ((a0 ||| a1) >>> 1) &&& 6
  let c1 := ((a2 >>> 1) &&& 4) ||| (if (a2 &&& 3) != 0 then 1 else 0)
  let c2 := ((a3 >>> 1) &&& 2) ||| (if (a3 &&& 3) != 0 then 1 else 0)
  (c0, c1, c2)

def hcQuot3 (q : Nat × Nat × Nat) : Bool :=
  (((q.1 &&& 2) != 0) && ((q.2.1 &&& 4) != 0) && ((q.2.2 &&& 1) != 0)) ||
  (((q.1 &&& 4) != 0) && ((q.2.2 &&& 2) != 0) && ((q.2.1 &&& 1) != 0))

def scQuot3 (q : Nat × Nat × Nat) : Bool :=
  let step (r0 r1 r2 : Nat) :=
    let r0' := (if (r0 &&& 2) != 0 then r0 ||| r1 else r0)
    let r0'' := (if (r0' &&& 4) != 0 then r0' ||| r2 else r0')
    let r1' := (if (r1 &&& 1) != 0 then r1 ||| r0 else r1)
    let r1'' := (if (r1' &&& 4) != 0 then r1' ||| r2 else r1')
    let r2' := (if (r2 &&& 1) != 0 then r2 ||| r0 else r2)
    let r2'' := (if (r2' &&& 2) != 0 then r2' ||| r1 else r2')
    (r0'', r1'', r2'')
  let s1 := step (1 ||| q.1) (2 ||| q.2.1) (4 ||| q.2.2)
  let s2 := step s1.1 s1.2.1 s1.2.2
  s2.1 == 7 && s2.2.1 == 7 && s2.2.2 == 7

theorem thm5_zeon_nilpotent_catches_g779_and_twin_fix :
    traceA4 6 1 8 1 = 2 ∧
    scCheck4 6 1 8 1 = true ∧
    hcQuot3 (digonQuotient3 6 1 8 1) = true ∧
    zeonSimpleCycles4 6 1 8 1 = 0 ∧
    digonQuotient3 6 1 8 1 = digonQuotient3 6 1 8 2 ∧
    zeonSimpleCycles4 6 1 8 2 = 1 := by
  decide

def oneDigonDefect (sub_m : Nat) : Nat × Nat × Nat :=
  let a0 := 2 ||| ((sub_m &&& 3) <<< 2)
  let a1 := 1 ||| (((sub_m >>> 2) &&& 3) <<< 2)
  let t1 := (sub_m >>> 4) &&& 7
  let a2 := (t1 &&& 3) ||| ((t1 &&& 4) <<< 1)
  let a3 := (sub_m >>> 7) &&& 7
  let q := digonQuotient3 a0 a1 a2 a3
  let scD := if scCheck4 a0 a1 a2 a3 != scQuot3 q then 1 else 0
  let hcg := zeonSimpleCycles4 a0 a1 a2 a3 > 0
  let hcc := hcQuot3 q
  let fp := if hcc && !hcg then 1 else 0
  let fn := if hcg && !hcc then 1 else 0
  (scD, fp, fn)

def sumDigonBlock (base : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | n + 1 =>
    let r := sumDigonBlock base n
    let d := oneDigonDefect (base + n)
    (r.1 + d.1, r.2.1 + d.2.1, r.2.2 + d.2.2)

def sumDigonOuter : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | b + 1 =>
    let r := sumDigonOuter b
    let d := sumDigonBlock (b * 32) 32
    (r.1 + d.1, r.2.1 + d.2.1, r.2.2 + d.2.2)

theorem thm6_k4_digon_renormalization_109_defects :
    sumDigonOuter 32 = (0, 78, 31) ∧ 78 + 31 = 109 := by
  decide

-- ============================================================
-- Pillar 4: P/NL 2-SAT Soundness & Petersen P10 Hypohamiltonian Trap
-- ============================================================

def sat2Formula (x0 x1 x2 : Bool) : Bool :=
  (!x0 || x1) && (!x1 || x2) && (x0 || x2)

def unsat2Formula (x0 x1 x2 : Bool) : Bool :=
  (!x0 || x1) && (!x1 || x2) && (!x2 || !x0) &&
  (x0 || !x1) && (x1 || !x2) && (x2 || x0)

theorem thm7_twosat_implication_cycle_soundness :
    sat2Formula true true true = true ∧
    (∀ x0 x1 x2 : Bool, unsat2Formula x0 x1 x2 = false) := by
  decide

def p10Adj (v : Nat) : Nat :=
  match v with
  | 0 => (1 <<< 1) ||| (1 <<< 4) ||| (1 <<< 5)
  | 1 => (1 <<< 0) ||| (1 <<< 2) ||| (1 <<< 6)
  | 2 => (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 7)
  | 3 => (1 <<< 2) ||| (1 <<< 4) ||| (1 <<< 8)
  | 4 => (1 <<< 3) ||| (1 <<< 0) ||| (1 <<< 9)
  | 5 => (1 <<< 0) ||| (1 <<< 7) ||| (1 <<< 8)
  | 6 => (1 <<< 1) ||| (1 <<< 8) ||| (1 <<< 9)
  | 7 => (1 <<< 2) ||| (1 <<< 9) ||| (1 <<< 5)
  | 8 => (1 <<< 3) ||| (1 <<< 5) ||| (1 <<< 6)
  | 9 => (1 <<< 4) ||| (1 <<< 6) ||| (1 <<< 7)
  | _ => 0

def p10Edge (u v : Nat) : Bool := ((p10Adj u >>> v) &&& 1) != 0

def p10Deg (v : Nat) : Nat :=
  (List.range 10).foldl (fun acc u => if p10Edge v u then acc + 1 else acc) 0

def p10Nbrs (v : Nat) : List Nat :=
  match v with
  | 0 => [1, 4, 5]
  | 1 => [0, 2, 6]
  | 2 => [1, 3, 7]
  | 3 => [2, 4, 8]
  | 4 => [3, 0, 9]
  | 5 => [0, 7, 8]
  | 6 => [1, 8, 9]
  | 7 => [2, 9, 5]
  | 8 => [3, 5, 6]
  | 9 => [4, 6, 7]
  | _ => []

def p10Dfs (ban start : Nat) : Nat → Nat → Nat → Bool
  | 0, u, _ => p10Edge u start
  | rem + 1, u, vis =>
    (p10Nbrs u).any (fun v =>
      v != ban && ((vis >>> v) &&& 1) == 0 &&
      p10Dfs ban start rem v (vis ||| (1 <<< v)))

def p10HasHam (ban : Nat) : Bool :=
  let start := if ban == 0 then 1 else 0
  let steps := if ban < 10 then 8 else 9
  p10Dfs ban start steps start (1 <<< start)

theorem thm8_petersen_hypohamiltonian_trap :
    (∀ v : Fin 10, p10Deg v.val = 3) ∧
    (∀ ban : Fin 10, p10HasHam ban.val = true) ∧
    p10HasHam 10 = false := by
  decide

-- ============================================================
-- 4 Broken-Model Negative Controls (All Refuted)
-- ============================================================

-- Neg Ctrl 1: Refutes broken XOR/mod-2 parity heuristic ("c_top % 2 == 0 => c_top == 0")
theorem neg_ctrl_xor_parity_misses_even_witt_ghost :
    ¬ (∀ f : Nat → Int, mobiusAt4 f 15 % 2 = 0 → mobiusAt4 f 15 = 0) := by
  intro h
  have h0 : mobiusAt4 xorPairGate 15 = 0 := h xorPairGate (by decide)
  have hne : mobiusAt4 xorPairGate 15 ≠ 0 := by decide
  exact hne h0

-- Neg Ctrl 2: Refutes broken raw-Mobius splitter ("d_top != 0 => cross_cumulants != 0")
theorem neg_ctrl_raw_mobius_falsely_blocks_parallel_split :
    ¬ (∀ f : Nat → Int, mobiusAt4 f 15 ≠ 0 → crossNZCount f ≠ 0) := by
  intro h
  have hne : crossNZCount fDisj ≠ 0 := h fDisj (by decide)
  have hz : crossNZCount fDisj = 0 := by decide
  exact hne hz

-- Neg Ctrl 3: Refutes broken reachability/walk-trace/quotient workflow verifier
theorem neg_ctrl_walk_trace_and_digon_quotient_false_pass_g779 :
    ¬ (∀ a0 a1 a2 a3 : Nat,
        scCheck4 a0 a1 a2 a3 = true → traceA4 a0 a1 a2 a3 > 0 →
        hcQuot3 (digonQuotient3 a0 a1 a2 a3) = true →
        zeonSimpleCycles4 a0 a1 a2 a3 > 0) := by
  intro h
  have hpos : zeonSimpleCycles4 6 1 8 1 > 0 := h 6 1 8 1 (by decide) (by decide) (by decide)
  have hz : zeonSimpleCycles4 6 1 8 1 = 0 := by decide
  rw [hz] at hpos
  exact Nat.not_lt_zero 0 hpos

-- Neg Ctrl 4: Refutes broken 1-node-drop canary heuristic on 3-regular graphs
theorem neg_ctrl_one_node_drop_canary_false_passes_petersen :
    ¬ (((∀ v : Fin 10, p10Deg v.val = 3) ∧ (∀ ban : Fin 10, p10HasHam ban.val = true)) →
        p10HasHam 10 = true) := by
  intro h
  have ht : p10HasHam 10 = true := h ⟨by decide, by decide⟩
  have hf : p10HasHam 10 = false := by decide
  rw [hf] at ht
  exact Bool.false_ne_true ht

#print axioms thm1_witt_ghost_xor_pair_gate
#print axioms thm2_bool4_ghost_partition_65536
#print axioms thm3_disjoint_shards_cumulant_zero
#print axioms thm4_entangled_quorum_cumulant_nonzero
#print axioms thm5_zeon_nilpotent_catches_g779_and_twin_fix
#print axioms thm6_k4_digon_renormalization_109_defects
#print axioms thm7_twosat_implication_cycle_soundness
#print axioms thm8_petersen_hypohamiltonian_trap
#print axioms neg_ctrl_xor_parity_misses_even_witt_ghost
#print axioms neg_ctrl_raw_mobius_falsely_blocks_parallel_split
#print axioms neg_ctrl_walk_trace_and_digon_quotient_false_pass_g779
#print axioms neg_ctrl_one_node_drop_canary_false_passes_petersen

end OmegaPnpDebugger
