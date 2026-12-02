import QECSoundness
import QECSoundnessD5
import QEC101_68_7_Def
import QEC101_68_7_Cert
import QEC104_71_7_Def
import QEC104_71_7_Cert
import QEC244_218_5_Def
import QEC244_218_5_Cert

/-!
# Exact-Distance Upper-Bound & Nontrivial Logical Operator Certificates (Paper #70 v1.0.1)

Proves **EXACT** pure minimum distances `d = 7`, `d = 7`, and `d = 5` for:
- `[[101, 68, 7]]` (`QEC101_68_7.G_code`)
- `[[104, 71, 7]]` (`QEC104_71_7.G_code`)
- `[[244, 218, 5]]` (`QEC244_218_5.G_code`)

by combining the exhaustive lower-bound certificates (`PureDistanceAtLeast7` / `PureDistanceAtLeast5`)
with an explicit weight-`d` nontrivial logical operator witness `L` and a dual stabilizer-commuting
Pauli witness `D` satisfying:
  1. `pauliWeight L = d`
  2. `∀ i : Fin r, sympIP (G i) L = false` (`L ∈ C(S)`)
  3. `∀ i : Fin r, sympIP (G i) D = false` (`D ∈ C(S)`) and `sympIP L D = true` (`⇒ L ∉ S`)

Zero placeholders, zero kernel-bypass evaluators, zero Mathlib, standard core axioms only.
-/

namespace QECExactDist

/-! ### Part 1: Generic Dual-Witness Non-Membership Meta-Theorem (for `QECSoundness`) -/

section D7
open QECSoundness

def pauliOfNat (n xNat zNat : Nat) : Pauli n :=
  (fun q => Nat.testBit xNat q.val, fun q => Nat.testBit zNat q.val)

def InStabilizerSpan {n r : Nat} (G : Fin r → Pauli n) (L : Pauli n) : Prop :=
  ∃ c : Fin r → Bool,
    ∀ q : Fin n,
      xorFold r (fun i => c i && (G i).1 q) = L.1 q ∧
      xorFold r (fun i => c i && (G i).2 q) = L.2 q

def NontrivialLogicalOfWeight {n r : Nat} (G : Fin r → Pauli n) (d : Nat) : Prop :=
  ∃ L : Pauli n,
    pauliWeight L = d ∧
    (∀ i : Fin r, sympIP (G i) L = false) ∧
    ¬ InStabilizerSpan G L

def PureDistanceExact7 {n r : Nat} (G : Fin r → Pauli n) : Prop :=
  PureDistanceAtLeast7 G ∧ NontrivialLogicalOfWeight G 7

private theorem and_comm_b (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

private theorem xorFold_and_right (m : Nat) (f : Fin m → Bool) (b : Bool) :
    (xorFold m f && b) = xorFold m (fun i => f i && b) := by
  rw [and_comm_b, ← xorFold_const_and]
  apply xorFold_congr
  intro i
  exact and_comm_b b (f i)

private theorem bool_dist_and_xor (c a b : Bool) :
    xor (c && a) (c && b) = (c && xor a b) := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem bool_and_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- If `D` commutes with every stabilizer generator `G i`, then `D` commutes with every
    element `L` in the `GF(2)` stabilizer span of `G`. -/
theorem sympIP_of_inStabilizerSpan {n r : Nat} (G : Fin r → Pauli n) (L D : Pauli n)
    (hD : ∀ i : Fin r, sympIP (G i) D = false)
    (hIn : InStabilizerSpan G L) :
    sympIP L D = false := by
  rcases hIn with ⟨c, hc⟩
  unfold sympIP
  have hstep1 :
      xorFold n (fun q => xor (L.1 q && D.2 q) (L.2 q && D.1 q)) =
      xorFold n (fun q =>
        xorFold r (fun i => c i && xor ((G i).1 q && D.2 q) ((G i).2 q && D.1 q))) := by
    apply xorFold_congr
    intro q
    rw [← (hc q).1, ← (hc q).2]
    rw [xorFold_and_right r (fun i => c i && (G i).1 q) (D.2 q)]
    rw [xorFold_and_right r (fun i => c i && (G i).2 q) (D.1 q)]
    rw [← xorFold_xor]
    apply xorFold_congr
    intro i
    rw [bool_and_assoc, bool_and_assoc, bool_dist_and_xor]
  rw [hstep1, xorFold_swap]
  have hstep2 :
      xorFold r (fun i => xorFold n (fun q => c i && xor ((G i).1 q && D.2 q) ((G i).2 q && D.1 q))) =
      xorFold r (fun _ => false) := by
    apply xorFold_congr
    intro i
    rw [xorFold_const_and]
    change (c i && sympIP (G i) D) = false
    rw [hD i]
    cases c i <;> rfl
  rw [hstep2, xorFold_false]

/-- Dual-witness certificate for `¬ InStabilizerSpan G L`: exhibiting one Pauli `D` that
    commutes with all generators `G i` and anticommutes with `L` rules out `L ∈ span(G)`. -/
theorem not_inStabilizerSpan_of_dual {n r : Nat} (G : Fin r → Pauli n) (L D : Pauli n)
    (hD : ∀ i : Fin r, sympIP (G i) D = false)
    (hLD : sympIP L D = true) :
    ¬ InStabilizerSpan G L := by
  intro hIn
  have hf := sympIP_of_inStabilizerSpan G L D hD hIn
  rw [hf] at hLD
  cases hLD

def checkCommutesAll {n r : Nat} (G : Fin r → Pauli n) (P : Pauli n) : Bool :=
  allFin r (fun i => !(sympIP (G i) P))

theorem commutesAll_of_check {n r : Nat} (G : Fin r → Pauli n) (P : Pauli n)
    (h : checkCommutesAll G P = true) :
    ∀ i : Fin r, sympIP (G i) P = false := by
  have hall := allFin_true_iff.mp h
  intro i
  have hi := hall i
  cases hval : sympIP (G i) P
  · rfl
  · rw [hval] at hi; cases hi

theorem nontrivialLogicalOfWeight_of_witness {n r d : Nat}
    (G : Fin r → Pauli n) (L D : Pauli n)
    (hwt : pauliWeight L = d)
    (hL : checkCommutesAll G L = true)
    (hD : checkCommutesAll G D = true)
    (hLD : sympIP L D = true) :
    NontrivialLogicalOfWeight G d :=
  ⟨L, hwt, commutesAll_of_check G L hL,
   not_inStabilizerSpan_of_dual G L D (commutesAll_of_check G D hD) hLD⟩

/-! ### Exact Distance `d = 7` Certificates for `[[101, 68, 7]]` and `[[104, 71, 7]]` -/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def L_101 : Pauli 101 :=
  pauliOfNat 101 0x2000000400082000080000 0x2200000400082000080004

def D_101 : Pauli 101 :=
  pauliOfNat 101 0x186b96adb 0x0

theorem logical_wt7_101_68_7 : NontrivialLogicalOfWeight QEC101_68_7.G_code 7 :=
  nontrivialLogicalOfWeight_of_witness QEC101_68_7.G_code L_101 D_101 rfl rfl rfl rfl

/-- EXACT DISTANCE CERTIFICATE: Pure `[[101, 68, 7]]` has exact minimum distance `d = 7`
    (`d >= 7` pure AND explicit weight-7 nontrivial logical operator `L_101 ∈ C(S) \ S`). -/
theorem world_record_qec_101_68_7_exact :
    AllCommute QEC101_68_7.G_code ∧
    LinearIndependentZ2 QEC101_68_7.G_code ∧
    PureDistanceExact7 QEC101_68_7.G_code :=
  ⟨QEC101_68_7_Cert.world_record_qec_101_68_7.1,
   QEC101_68_7_Cert.world_record_qec_101_68_7.2.1,
   ⟨QEC101_68_7_Cert.world_record_qec_101_68_7.2.2, logical_wt7_101_68_7⟩⟩

def L_104 : Pauli 104 :=
  pauliOfNat 104 0x80000200000110002001 0x40

def D_104 : Pauli 104 :=
  pauliOfNat 104 0x96c953bf3 0x0

theorem logical_wt7_104_71_7 : NontrivialLogicalOfWeight QEC104_71_7.G_code 7 :=
  nontrivialLogicalOfWeight_of_witness QEC104_71_7.G_code L_104 D_104 rfl rfl rfl rfl

/-- EXACT DISTANCE CERTIFICATE: Pure `[[104, 71, 7]]` has exact minimum distance `d = 7`
    (`d >= 7` pure AND explicit weight-7 nontrivial logical operator `L_104 ∈ C(S) \ S`). -/
theorem world_record_qec_104_71_7_exact :
    AllCommute QEC104_71_7.G_code ∧
    LinearIndependentZ2 QEC104_71_7.G_code ∧
    PureDistanceExact7 QEC104_71_7.G_code :=
  ⟨QEC104_71_7_Cert.world_record_qec_104_71_7.1,
   QEC104_71_7_Cert.world_record_qec_104_71_7.2.1,
   ⟨QEC104_71_7_Cert.world_record_qec_104_71_7.2.2, logical_wt7_104_71_7⟩⟩

/-! ### Broken-Model Negative Controls (Exact-Distance Definitions) -/

private def G_singleX : Fin 1 → Pauli 2 := fun _ => pauliOfNat 2 1 0
private def G_singleZ : Fin 1 → Pauli 2 := fun _ => pauliOfNat 2 0 1

/-- Negative Control 1: A stabilizer generator `X_0` lies IN `InStabilizerSpan`, so it CANNOT
    serve as a nontrivial logical operator witness. -/
theorem neg_ctrl_exact_in_span : InStabilizerSpan G_singleX (pauliOfNat 2 1 0) := by
  refine ⟨fun _ => true, fun q => ?_⟩
  rcases q with ⟨v, hv⟩
  cases v with
  | zero =>
    have hq : (⟨0, hv⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    rw [hq]
    exact ⟨rfl, rfl⟩
  | succ v' =>
    cases v' with
    | zero =>
      have hq : (⟨1, hv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
      rw [hq]
      exact ⟨rfl, rfl⟩
    | succ _ => omega

/-- Negative Control 2: `X_0` anticommutes with `Z_0`, so it is rejected by the centralizer check. -/
theorem neg_ctrl_exact_anticomm : ¬ (∀ i : Fin 1, sympIP (G_singleZ i) (pauliOfNat 2 1 0) = false) := by
  intro h
  have h0 := h ⟨0, by decide⟩
  have h1 : sympIP (G_singleZ ⟨0, by decide⟩) (pauliOfNat 2 1 0) = true := rfl
  rw [h1] at h0
  cases h0

/-- Negative Control 3: The trivial `[[2, 1, 1]]` code `G = ![Z_0]` fails `PureDistanceExact7`. -/
theorem neg_ctrl_exact_wrong_dist : ¬ PureDistanceExact7 G_singleZ := by
  intro h
  have h7 := h.1 (pauliOfNat 2 0 2) (by decide) (by decide)
  rcases h7 with ⟨i, hi⟩
  have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi0
  have hf : sympIP (G_singleZ ⟨0, by decide⟩) (pauliOfNat 2 0 2) = false := rfl
  rw [hf] at hi
  cases hi

end D7

/-! ### Part 2: Generic Dual-Witness Non-Membership Meta-Theorem (for `QECSoundnessD5`) -/

section D5
open QECSoundnessD5

def pauliOfNatD5 (n xNat zNat : Nat) : Pauli n :=
  (fun q => Nat.testBit xNat q.val, fun q => Nat.testBit zNat q.val)

def InStabilizerSpanD5 {n r : Nat} (G : Fin r → Pauli n) (L : Pauli n) : Prop :=
  ∃ c : Fin r → Bool,
    ∀ q : Fin n,
      xorFold r (fun i => c i && (G i).1 q) = L.1 q ∧
      xorFold r (fun i => c i && (G i).2 q) = L.2 q

def NontrivialLogicalOfWeightD5 {n r : Nat} (G : Fin r → Pauli n) (d : Nat) : Prop :=
  ∃ L : Pauli n,
    pauliWeight L = d ∧
    (∀ i : Fin r, sympIP (G i) L = false) ∧
    ¬ InStabilizerSpanD5 G L

def PureDistanceExact5 {n r : Nat} (G : Fin r → Pauli n) : Prop :=
  PureDistanceAtLeast5 G ∧ NontrivialLogicalOfWeightD5 G 5

private theorem and_comm_b5 (a b : Bool) : (a && b) = (b && a) := by
  cases a <;> cases b <;> rfl

private theorem xorFold_and_right5 (m : Nat) (f : Fin m → Bool) (b : Bool) :
    (xorFold m f && b) = xorFold m (fun i => f i && b) := by
  rw [and_comm_b5, ← xorFold_const_and]
  apply xorFold_congr
  intro i
  exact and_comm_b5 b (f i)

private theorem bool_dist_and_xor5 (c a b : Bool) :
    xor (c && a) (c && b) = (c && xor a b) := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem bool_and_assoc5 (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sympIP_of_inStabilizerSpanD5 {n r : Nat} (G : Fin r → Pauli n) (L D : Pauli n)
    (hD : ∀ i : Fin r, sympIP (G i) D = false)
    (hIn : InStabilizerSpanD5 G L) :
    sympIP L D = false := by
  rcases hIn with ⟨c, hc⟩
  unfold sympIP
  have hstep1 :
      xorFold n (fun q => xor (L.1 q && D.2 q) (L.2 q && D.1 q)) =
      xorFold n (fun q =>
        xorFold r (fun i => c i && xor ((G i).1 q && D.2 q) ((G i).2 q && D.1 q))) := by
    apply xorFold_congr
    intro q
    rw [← (hc q).1, ← (hc q).2]
    rw [xorFold_and_right5 r (fun i => c i && (G i).1 q) (D.2 q)]
    rw [xorFold_and_right5 r (fun i => c i && (G i).2 q) (D.1 q)]
    rw [← xorFold_xor]
    apply xorFold_congr
    intro i
    rw [bool_and_assoc5, bool_and_assoc5, bool_dist_and_xor5]
  rw [hstep1, xorFold_swap]
  have hstep2 :
      xorFold r (fun i => xorFold n (fun q => c i && xor ((G i).1 q && D.2 q) ((G i).2 q && D.1 q))) =
      xorFold r (fun _ => false) := by
    apply xorFold_congr
    intro i
    rw [xorFold_const_and]
    change (c i && sympIP (G i) D) = false
    rw [hD i]
    cases c i <;> rfl
  rw [hstep2, xorFold_false]

theorem not_inStabilizerSpanD5_of_dual {n r : Nat} (G : Fin r → Pauli n) (L D : Pauli n)
    (hD : ∀ i : Fin r, sympIP (G i) D = false)
    (hLD : sympIP L D = true) :
    ¬ InStabilizerSpanD5 G L := by
  intro hIn
  have hf := sympIP_of_inStabilizerSpanD5 G L D hD hIn
  rw [hf] at hLD
  cases hLD

def checkCommutesAllD5 {n r : Nat} (G : Fin r → Pauli n) (P : Pauli n) : Bool :=
  allFin r (fun i => !(sympIP (G i) P))

theorem commutesAllD5_of_check {n r : Nat} (G : Fin r → Pauli n) (P : Pauli n)
    (h : checkCommutesAllD5 G P = true) :
    ∀ i : Fin r, sympIP (G i) P = false := by
  have hall := allFin_true_iff.mp h
  intro i
  have hi := hall i
  cases hval : sympIP (G i) P
  · rfl
  · rw [hval] at hi; cases hi

theorem nontrivialLogicalOfWeightD5_of_witness {n r d : Nat}
    (G : Fin r → Pauli n) (L D : Pauli n)
    (hwt : pauliWeight L = d)
    (hL : checkCommutesAllD5 G L = true)
    (hD : checkCommutesAllD5 G D = true)
    (hLD : sympIP L D = true) :
    NontrivialLogicalOfWeightD5 G d :=
  ⟨L, hwt, commutesAllD5_of_check G L hL,
   not_inStabilizerSpanD5_of_dual G L D (commutesAllD5_of_check G D hD) hLD⟩

/-! ### Exact Distance `d = 5` Certificate for `[[244, 218, 5]]` -/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def L_244 : Pauli 244 :=
  pauliOfNatD5 244
    0x800000005000000000000000000000000000000000000
    0x4000000000000000800000000000020000000000000000000000000000000

def D_244 : Pauli 244 :=
  pauliOfNatD5 244 0x20000000000000000000000004ebdcd9 0x0

theorem logical_wt5_244_218_5 : NontrivialLogicalOfWeightD5 QEC244_218_5.G_code 5 :=
  nontrivialLogicalOfWeightD5_of_witness QEC244_218_5.G_code L_244 D_244 rfl rfl rfl rfl

/-- EXACT DISTANCE CERTIFICATE: Pure `[[244, 218, 5]]` has exact minimum distance `d = 5`
    (`d >= 5` pure AND explicit weight-5 nontrivial logical operator `L_244 ∈ C(S) \ S`). -/
theorem world_record_qec_244_218_5_exact :
    AllCommute QEC244_218_5.G_code ∧
    LinearIndependentZ2 QEC244_218_5.G_code ∧
    PureDistanceExact5 QEC244_218_5.G_code :=
  ⟨QEC244_218_5_Cert.world_record_qec_244_218_5.1,
   QEC244_218_5_Cert.world_record_qec_244_218_5.2.1,
   ⟨QEC244_218_5_Cert.world_record_qec_244_218_5.2.2, logical_wt5_244_218_5⟩⟩

end D5

end QECExactDist

#print axioms QECExactDist.world_record_qec_101_68_7_exact
#print axioms QECExactDist.world_record_qec_104_71_7_exact
#print axioms QECExactDist.world_record_qec_244_218_5_exact
#print axioms QECExactDist.logical_wt7_101_68_7
#print axioms QECExactDist.logical_wt7_104_71_7
#print axioms QECExactDist.logical_wt5_244_218_5
#print axioms QECExactDist.neg_ctrl_exact_in_span
#print axioms QECExactDist.neg_ctrl_exact_anticomm
#print axioms QECExactDist.neg_ctrl_exact_wrong_dist
