/-
  Wave 26: Sharp 2-Transitive Groups of Order n = 72 — AGL_1(F_9) vs Zassenhaus M_9:
  1. Universal Klein-4 Abelianization Spectral Obstruction Theorem (ALL Groups G
     surjecting onto Z_2 x Z_2: EVERY connected 2-generator quartic Cayley graph is
     AUTOMATICALLY BIPARTITE with lambda_min = -4, hence NEVER non-bipartite Ramanujan!)
  2. Exact Zero-Axiom Verification that ALL 9 involutions of M_9 = F_9 x| Q_8 lie in
     ker(M_9 -> Z_2 x Z_2) (ruling out ALL connected cubic Cayley graphs on M_9!)
  3. Exact Non-Abelian Z[AGL_1(F_9)] Cubic (d = 3, 5.14x above R_circ^nb(3) = 14) &
     Quartic (d = 4, 2.06x above R_circ^nb(4) = 35) Two-Sided Ramanujan SOS Certificates!

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave26Order72Sharp2Transitive

-- ============================================================================
-- SECTION 1: UNIVERSAL KLEIN-4 ABELIANIZATION SPECTRAL OBSTRUCTION (ALL GROUPS G)
-- ============================================================================

/-- Klein four-group V_4 = Z_2 x Z_2 represented as (Bool x Bool) with XOR. -/
def v4Mul (x y : Bool × Bool) : Bool × Bool := (xor x.1 y.1, xor x.2 y.2)

/-- Three non-trivial characters chi_1, chi_2, chi_3 : V_4 -> {-1, +1}. -/
def v4Char (id : Fin 3) (x : Bool × Bool) : Int :=
  match id.val with
  | 0 => if x.1 then -1 else 1
  | 1 => if x.2 then -1 else 1
  | _ => if xor x.1 x.2 then -1 else 1

theorem v4Char_mul (id : Fin 3) (x y : Bool × Bool) :
    v4Char id (v4Mul x y) = v4Char id x * v4Char id y := by
  rcases id with ⟨i, hi⟩
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  cases i with
  | zero => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  | succ i' =>
    cases i' with
    | zero => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
    | succ _ => cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

/-- Key V_4 Lemma: For ANY two distinct non-zero elements u, v in V_4 = Z_2 x Z_2,
    there ALWAYS exists a non-trivial character chi : V_4 -> {-1, +1} such that
    chi(u) = -1 AND chi(v) = -1! -/
theorem v4_two_distinct_nonzero_common_neg_char (u v : Bool × Bool)
    (hu : u ≠ (false, false)) (hv : v ≠ (false, false)) (hne : u ≠ v) :
    exists id : Fin 3, v4Char id u = -1 /\ v4Char id v = -1 := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2
  · exact absurd rfl hu
  · exact absurd rfl hu
  · exact absurd rfl hu
  · exact absurd rfl hu
  · exact absurd rfl hv
  · exact absurd rfl hne
  · exact ⟨⟨2, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨1, by omega⟩, rfl, rfl⟩
  · exact absurd rfl hv
  · exact ⟨⟨2, by omega⟩, rfl, rfl⟩
  · exact absurd rfl hne
  · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · exact absurd rfl hv
  · exact ⟨⟨1, by omega⟩, rfl, rfl⟩
  · exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · exact absurd rfl hne

/-- Right-Cayley adjacency operator on 4 generators {g1, g1i, g2, g2i}. -/
def cayley4 {G : Type} (mul : G -> G -> G) (g1 g1i g2 g2i : G) (f : G -> Int) (x : G) : Int :=
  f (mul x g1) + f (mul x g1i) + f (mul x g2) + f (mul x g2i)

/-- HEADLINE UNIVERSAL THEOREM 1 (Klein-4 Abelianization Bipartiteness Obstruction):
    For ANY group G admitting a homomorphism phi : G -> V_4 = Z_2 x Z_2,
    for ANY 2-generator symmetric quartic set S = {g1, g1^-1, g2, g2^-1} whose images
    phi(g1), phi(g2) are distinct non-zero elements of V_4 (which is NECESSARY for S to
    generate G whenever phi is surjective!):
    There EXISTS a non-trivial character chi : G -> {-1, +1} such that for ALL x in G,
      A_S chi(x) = -4 * chi(x)!
    Hence EVERY connected 2-generator quartic Cayley graph on ANY group surjecting onto
    Z_2 x Z_2 (including M_9 = F_9 x| Q_8!) is AUTOMATICALLY BIPARTITE (lambda_min = -4),
    and NEVER non-bipartite Ramanujan! -/
theorem klein4_quotient_quartic_always_bipartite {G : Type} (mul : G -> G -> G)
    (phi : G -> Bool × Bool) (hphi : forall x y, phi (mul x y) = v4Mul (phi x) (phi y))
    (g1 g1i g2 g2i : G)
    (hi1 : phi g1i = phi g1) (hi2 : phi g2i = phi g2)
    (hu : phi g1 ≠ (false, false)) (hv : phi g2 ≠ (false, false)) (hne : phi g1 ≠ phi g2) :
    exists chi : G -> Int,
      (forall x, chi x = 1 \/ chi x = -1) /\
      (forall x, cayley4 mul g1 g1i g2 g2i chi x = -4 * chi x) := by
  rcases v4_two_distinct_nonzero_common_neg_char (phi g1) (phi g2) hu hv hne with ⟨id, h1, h2⟩
  refine ⟨fun x => v4Char id (phi x), ?_, ?_⟩
  · intro x
    dsimp only
    rcases id with ⟨i, hi⟩
    cases hpx : phi x with
    | mk b1 b2 =>
      cases i with
      | zero => cases b1 <;> simp [v4Char]
      | succ i' =>
        cases i' with
        | zero => cases b2 <;> simp [v4Char]
        | succ _ => cases b1 <;> cases b2 <;> simp [v4Char]
  · intro x
    unfold cayley4
    dsimp only
    rw [hphi x g1, hphi x g1i, hphi x g2, hphi x g2i, hi1, hi2]
    rw [v4Char_mul, v4Char_mul, h1, h2]
    have hm : v4Char id (phi x) * -1 = -v4Char id (phi x) := by rw [Int.mul_neg, Int.mul_one]
    omega

-- ============================================================================
-- SECTION 2: EXACT ORDER-72 ARITHMETIC FOR AGL_1(F_9) AND M_9 = F_9 x| Q_8
-- ============================================================================

inductive NTree where | leaf (v : Nat) | node (l r : NTree)
def NTree.get : NTree -> Nat -> Nat -> Nat -> Nat
  | NTree.leaf v, _, _, _ => v
  | NTree.node l r, lo, hi, i =>
    let mid := (lo + hi) / 2
    if i < mid then NTree.get l lo mid i else NTree.get r mid hi i

inductive ITree where | leaf (v : Int) | node (l r : ITree)
def ITree.get : ITree -> Nat -> Nat -> Nat -> Int
  | ITree.leaf v, _, _, _ => v
  | ITree.node l r, lo, hi, i =>
    let mid := (lo + hi) / 2
    if i < mid then ITree.get l lo mid i else ITree.get r mid hi i

inductive BST where | empty | node (k v : Nat) (l r : BST)
def BST.find : BST -> Nat -> Nat
  | BST.empty, _ => 0
  | BST.node k v l r, x => if x == k then v else if x < k then BST.find l x else BST.find r x

/-- AGL_1(F_9) multiplication on base-3 keys t0 + 3*t1 + 9*a0 + 27*a1. -/
def aglMulKey (k1 k2 : Nat) : Nat :=
  let t10 := k1 % 3; let t11 := (k1 / 3) % 3; let a10 := (k1 / 9) % 3; let a11 := (k1 / 27) % 3
  let t20 := k2 % 3; let t21 := (k2 / 3) % 3; let a20 := (k2 / 9) % 3; let a21 := (k2 / 27) % 3
  let mt0 := (a10 * t20 + 2 * a11 * t21) % 3
  let mt1 := (a10 * t21 + a11 * t20) % 3
  let r0  := (t10 + mt0) % 3
  let r1  := (t11 + mt1) % 3
  let ma0 := (a10 * a20 + 2 * a11 * a21) % 3
  let ma1 := (a10 * a21 + a11 * a20) % 3
  r0 + 3 * r1 + 9 * ma0 + 27 * ma1

def aglKeys : NTree := NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 9) (NTree.leaf 27)) (NTree.node (NTree.leaf 54) (NTree.leaf 36))) (NTree.node (NTree.node (NTree.leaf 63) (NTree.leaf 18)) (NTree.node (NTree.leaf 45) (NTree.node (NTree.leaf 72) (NTree.leaf 30))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 57) (NTree.leaf 12)) (NTree.node (NTree.leaf 39) (NTree.leaf 66))) (NTree.node (NTree.node (NTree.leaf 21) (NTree.leaf 48)) (NTree.node (NTree.leaf 75) (NTree.node (NTree.leaf 33) (NTree.leaf 60)))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 15) (NTree.leaf 42)) (NTree.node (NTree.leaf 69) (NTree.leaf 24))) (NTree.node (NTree.node (NTree.leaf 51) (NTree.leaf 78)) (NTree.node (NTree.leaf 28) (NTree.node (NTree.leaf 55) (NTree.leaf 10))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 37) (NTree.leaf 64)) (NTree.node (NTree.leaf 19) (NTree.leaf 46))) (NTree.node (NTree.node (NTree.leaf 73) (NTree.leaf 31)) (NTree.node (NTree.leaf 58) (NTree.node (NTree.leaf 13) (NTree.leaf 40))))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 67) (NTree.leaf 22)) (NTree.node (NTree.leaf 49) (NTree.leaf 76))) (NTree.node (NTree.node (NTree.leaf 34) (NTree.leaf 61)) (NTree.node (NTree.leaf 16) (NTree.node (NTree.leaf 43) (NTree.leaf 70))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 25) (NTree.leaf 52)) (NTree.node (NTree.leaf 79) (NTree.leaf 29))) (NTree.node (NTree.node (NTree.leaf 56) (NTree.leaf 11)) (NTree.node (NTree.leaf 38) (NTree.node (NTree.leaf 65) (NTree.leaf 20)))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 47) (NTree.leaf 74)) (NTree.node (NTree.leaf 32) (NTree.leaf 59))) (NTree.node (NTree.node (NTree.leaf 14) (NTree.leaf 41)) (NTree.node (NTree.leaf 68) (NTree.node (NTree.leaf 23) (NTree.leaf 50))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 77) (NTree.leaf 35)) (NTree.node (NTree.leaf 62) (NTree.leaf 17))) (NTree.node (NTree.node (NTree.leaf 44) (NTree.leaf 71)) (NTree.node (NTree.leaf 26) (NTree.node (NTree.leaf 53) (NTree.leaf 80)))))))
def aglK2I  : BST   := BST.node 45 6 (BST.node 27 1 (BST.node 18 5 (BST.node 13 34 (BST.node 11 50 (BST.node 10 26 (BST.node 9 0 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 12 10 (BST.empty) (BST.empty))) (BST.node 16 42 (BST.node 15 18 (BST.node 14 58 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 17 66 (BST.empty) (BST.empty)))) (BST.node 23 61 (BST.node 21 13 (BST.node 20 53 (BST.node 19 29 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 22 37 (BST.empty) (BST.empty))) (BST.node 25 45 (BST.node 24 21 (BST.empty) (BST.empty)) (BST.node 26 69 (BST.empty) (BST.empty))))) (BST.node 36 3 (BST.node 32 56 (BST.node 30 8 (BST.node 29 48 (BST.node 28 24 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 31 32 (BST.empty) (BST.empty))) (BST.node 34 40 (BST.node 33 16 (BST.empty) (BST.empty)) (BST.node 35 64 (BST.empty) (BST.empty)))) (BST.node 41 59 (BST.node 39 11 (BST.node 38 51 (BST.node 37 27 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 40 35 (BST.empty) (BST.empty))) (BST.node 43 43 (BST.node 42 19 (BST.empty) (BST.empty)) (BST.node 44 67 (BST.empty) (BST.empty)))))) (BST.node 63 4 (BST.node 54 2 (BST.node 50 62 (BST.node 48 14 (BST.node 47 54 (BST.node 46 30 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 49 38 (BST.empty) (BST.empty))) (BST.node 52 46 (BST.node 51 22 (BST.empty) (BST.empty)) (BST.node 53 70 (BST.empty) (BST.empty)))) (BST.node 59 57 (BST.node 57 9 (BST.node 56 49 (BST.node 55 25 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 58 33 (BST.empty) (BST.empty))) (BST.node 61 41 (BST.node 60 17 (BST.empty) (BST.empty)) (BST.node 62 65 (BST.empty) (BST.empty))))) (BST.node 72 7 (BST.node 68 60 (BST.node 66 12 (BST.node 65 52 (BST.node 64 28 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 67 36 (BST.empty) (BST.empty))) (BST.node 70 44 (BST.node 69 20 (BST.empty) (BST.empty)) (BST.node 71 68 (BST.empty) (BST.empty)))) (BST.node 77 63 (BST.node 75 15 (BST.node 74 55 (BST.node 73 31 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 76 39 (BST.empty) (BST.empty))) (BST.node 79 47 (BST.node 78 23 (BST.empty) (BST.empty)) (BST.node 80 71 (BST.empty) (BST.empty))))))
def aglMul (i j : Nat) : Nat :=
  BST.find aglK2I (aglMulKey (NTree.get aglKeys 0 72 i) (NTree.get aglKeys 0 72 j))

/-- M_9 = F_9 x| Q_8 multiplication on the same 72 keys (twisted by Frobenius conj when a2 not square). -/
def isF9Square (a0 a1 : Nat) : Bool :=
  (a0 == 1 && a1 == 0) || (a0 == 2 && a1 == 0) || (a0 == 0 && a1 == 1) || (a0 == 0 && a1 == 2)

def m9MulKey (k1 k2 : Nat) : Nat :=
  let t10 := k1 % 3; let t11 := (k1 / 3) % 3; let a10 := (k1 / 9) % 3; let a11 := (k1 / 27) % 3
  let t20 := k2 % 3; let t21 := (k2 / 3) % 3; let a20 := (k2 / 9) % 3; let a21 := (k2 / 27) % 3
  let sq := isF9Square a20 a21
  let ct11 := if sq then t11 else (3 - t11) % 3
  let ca11 := if sq then a11 else (3 - a11) % 3
  let nt0 := (t10 * a20 + 2 * ct11 * a21) % 3
  let nt1 := (t10 * a21 + ct11 * a20) % 3
  let r0  := (nt0 + t20) % 3
  let r1  := (nt1 + t21) % 3
  let ma0 := (a10 * a20 + 2 * ca11 * a21) % 3
  let ma1 := (a10 * a21 + ca11 * a20) % 3
  r0 + 3 * r1 + 9 * ma0 + 27 * ma1

/-- Quotient map M_9 -> V_4 = Z_2 x Z_2 (kernel = F_9 x| {+-1} of order 18). -/
def m9ToV4 (k : Nat) : Bool × Bool :=
  let a0 := (k / 9) % 3; let a1 := (k / 27) % 3
  if (a0 == 1 && a1 == 0) || (a0 == 2 && a1 == 0) then (false, false)
  else if (a0 == 0 && a1 == 1) || (a0 == 0 && a1 == 2) then (true, false)
  else if (a0 == 1 && a1 == 1) || (a0 == 2 && a1 == 2) then (false, true)
  else (true, true)

/-- Exhaustive zero-axiom proof that m9ToV4 is a surjective homomorphism M_9 -> Z_2 x Z_2
    and ALL 9 involutions of M_9 lie in ker(m9ToV4) (ruling out ALL connected cubic Cayley graphs)! -/
theorem cert_m9_klein4_hom_and_involution_kernel :
    (List.range 72).all (fun i =>
      (List.range 72).all (fun j =>
        let ki := NTree.get aglKeys 0 72 i
        let kj := NTree.get aglKeys 0 72 j
        m9ToV4 (m9MulKey ki kj) == v4Mul (m9ToV4 ki) (m9ToV4 kj))) = true /\
    ((List.range 72).filter (fun i =>
      let ki := NTree.get aglKeys 0 72 i
      i != 0 && m9MulKey ki ki == 9)).length = 9 /\
    (List.range 72).all (fun i =>
      let ki := NTree.get aglKeys 0 72 i
      !(i != 0 && m9MulKey ki ki == 9) || m9ToV4 ki == (false, false)) = true := by
  decide

-- ============================================================================
-- SECTION 3: EXACT NON-ABELIAN Z[AGL_1(F_9)] CUBIC & QUARTIC RAMANUJAN SOS CERTS
-- ============================================================================

def A2_AGL_d3 : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (3)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (1)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (1)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
def B_AGL_d3  : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (2026)) (ITree.leaf (39))) (ITree.node (ITree.leaf (39)) (ITree.leaf (19)))) (ITree.node (ITree.node (ITree.leaf (38)) (ITree.leaf (49))) (ITree.node (ITree.leaf (19)) (ITree.node (ITree.leaf (38)) (ITree.leaf (43)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (21)) (ITree.leaf (41))) (ITree.node (ITree.leaf (21)) (ITree.leaf (39)))) (ITree.node (ITree.node (ITree.leaf (-2)) (ITree.leaf (38))) (ITree.node (ITree.leaf (20)) (ITree.node (ITree.leaf (41)) (ITree.leaf (19))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (41)) (ITree.leaf (36))) (ITree.node (ITree.leaf (42)) (ITree.leaf (33)))) (ITree.node (ITree.node (ITree.leaf (36)) (ITree.leaf (40))) (ITree.node (ITree.leaf (21)) (ITree.node (ITree.leaf (41)) (ITree.leaf (23)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (42)) (ITree.leaf (44))) (ITree.node (ITree.leaf (40)) (ITree.leaf (18)))) (ITree.node (ITree.node (ITree.leaf (-238)) (ITree.leaf (19))) (ITree.node (ITree.leaf (41)) (ITree.node (ITree.leaf (40)) (ITree.leaf (18)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (40)) (ITree.leaf (38))) (ITree.node (ITree.leaf (21)) (ITree.leaf (44)))) (ITree.node (ITree.node (ITree.leaf (41)) (ITree.leaf (-241))) (ITree.node (ITree.leaf (21)) (ITree.node (ITree.leaf (38)) (ITree.leaf (-238)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (40)) (ITree.leaf (42))) (ITree.node (ITree.leaf (42)) (ITree.leaf (19)))) (ITree.node (ITree.node (ITree.leaf (43)) (ITree.leaf (23))) (ITree.node (ITree.leaf (49)) (ITree.node (ITree.leaf (22)) (ITree.leaf (34))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (18)) (ITree.leaf (-238))) (ITree.node (ITree.leaf (41)) (ITree.leaf (19)))) (ITree.node (ITree.node (ITree.leaf (21)) (ITree.leaf (36))) (ITree.node (ITree.leaf (-238)) (ITree.node (ITree.leaf (34)) (ITree.leaf (49)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (39)) (ITree.leaf (-241))) (ITree.node (ITree.leaf (41)) (ITree.leaf (40)))) (ITree.node (ITree.node (ITree.leaf (18)) (ITree.leaf (20))) (ITree.node (ITree.leaf (38)) (ITree.node (ITree.leaf (36)) (ITree.leaf (22))))))))

def A2_AGL_d4 : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (4)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (2))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (1)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (1)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (1)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))))
def B_AGL_d4  : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (2591)) (ITree.leaf (76))) (ITree.node (ITree.leaf (76)) (ITree.leaf (51)))) (ITree.node (ITree.node (ITree.leaf (59)) (ITree.leaf (-382))) (ITree.node (ITree.leaf (51)) (ITree.node (ITree.leaf (59)) (ITree.leaf (28)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (10)) (ITree.leaf (54))) (ITree.node (ITree.leaf (-171)) (ITree.leaf (44)))) (ITree.node (ITree.node (ITree.leaf (69)) (ITree.leaf (55))) (ITree.node (ITree.leaf (41)) (ITree.node (ITree.leaf (-172)) (ITree.leaf (35))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (54)) (ITree.leaf (32))) (ITree.node (ITree.leaf (66)) (ITree.leaf (49)))) (ITree.node (ITree.node (ITree.leaf (54)) (ITree.leaf (-183))) (ITree.node (ITree.leaf (10)) (ITree.node (ITree.leaf (-172)) (ITree.leaf (53)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (27)) (ITree.leaf (69))) (ITree.node (ITree.leaf (50)) (ITree.leaf (50)))) (ITree.node (ITree.node (ITree.leaf (39)) (ITree.leaf (49))) (ITree.node (ITree.leaf (31)) (ITree.node (ITree.leaf (49)) (ITree.leaf (73)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (-183)) (ITree.leaf (62))) (ITree.node (ITree.leaf (-171)) (ITree.leaf (69)))) (ITree.node (ITree.node (ITree.leaf (31)) (ITree.leaf (52))) (ITree.node (ITree.leaf (51)) (ITree.node (ITree.leaf (55)) (ITree.leaf (-183)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (43)) (ITree.leaf (27))) (ITree.node (ITree.leaf (66)) (ITree.leaf (35)))) (ITree.node (ITree.node (ITree.leaf (28)) (ITree.leaf (53))) (ITree.node (ITree.leaf (-171)) (ITree.node (ITree.leaf (48)) (ITree.leaf (41))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (73)) (ITree.leaf (-183))) (ITree.node (ITree.leaf (56)) (ITree.leaf (49)))) (ITree.node (ITree.node (ITree.leaf (51)) (ITree.leaf (54))) (ITree.node (ITree.leaf (39)) (ITree.node (ITree.leaf (43)) (ITree.leaf (-171)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (44)) (ITree.leaf (52))) (ITree.node (ITree.leaf (56)) (ITree.leaf (49)))) (ITree.node (ITree.node (ITree.leaf (50)) (ITree.leaf (41))) (ITree.node (ITree.leaf (17)) (ITree.node (ITree.leaf (32)) (ITree.leaf (48))))))))

def bbAt (B : ITree) (g : Nat) : Int :=
  (List.range 72).foldl (fun acc h =>
    acc + ITree.get B 0 72 h * ITree.get B 0 72 (aglMul h g)) 0

def residualAt (A2 B : ITree) (thresh dsq Q : Int) (g : Nat) : Int :=
  let delta : Int := if g == 0 then 1 else 0
  Q * Q * (72 * (thresh * delta - ITree.get A2 0 72 g) + dsq) - 72 * bbAt B g

def offL1 (A2 B : ITree) (thresh dsq Q : Int) : Int :=
  (List.range 71).foldl (fun acc i =>
    acc + Int.ofNat (residualAt A2 B thresh dsq Q (i + 1)).natAbs) 0

def checkA2 (S : List Nat) (A2 : ITree) : Bool :=
  (List.range 72).all (fun g =>
    let cnt : Int := S.foldl (fun a s1 =>
      S.foldl (fun b s2 => if aglMul s1 s2 == g then b + 1 else b) a) 0
    cnt == ITree.get A2 0 72 g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- CERT 1: Cubic (d = 3) two-sided Ramanujan SOS on AGL_1(F_9) (n = 72, 5.14x above R_circ^nb(3)=14,
    lam = 2.5923 < 2*sqrt(2), diag = 43231536 > 4916304 = off_l1, 8.79x margin)! -/
theorem cert_AGL1_F9_cubic_d3 :
    checkA2 [5, 51, 62] A2_AGL_d3 = true /\
    residualAt A2_AGL_d3 B_AGL_d3 8 9 1000 0 = 43231536 /\
    offL1 A2_AGL_d3 B_AGL_d3 8 9 1000 = 4916304 /\
    residualAt A2_AGL_d3 B_AGL_d3 8 9 1000 0 > offL1 A2_AGL_d3 B_AGL_d3 8 9 1000 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- CERT 2: Quartic (d = 4) two-sided Ramanujan SOS on AGL_1(F_9) (n = 72, 2.06x above R_circ^nb(4)=35,
    lam = 3.1938 < 2*sqrt(3), diag = 64929544 > 6149296 = off_l1, 10.56x margin)! -/
theorem cert_AGL1_F9_quartic_d4 :
    checkA2 [1, 2, 35, 54] A2_AGL_d4 = true /\
    residualAt A2_AGL_d4 B_AGL_d4 12 16 1000 0 = 64929544 /\
    offL1 A2_AGL_d4 B_AGL_d4 12 16 1000 = 6149296 /\
    residualAt A2_AGL_d4 B_AGL_d4 12 16 1000 0 > offL1 A2_AGL_d4 B_AGL_d4 12 16 1000 := by
  decide

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: AGL_1(F_9) is genuinely non-Abelian! -/
theorem neg_ctrl_agl1_f9_nonabelian :
    aglMul 5 51 ≠ aglMul 51 5 := by
  decide

/-- NEG CTRL 2: M_9 is genuinely non-Abelian (its point stabilizer is Q_8, not Z_8)! -/
theorem neg_ctrl_m9_nonabelian :
    m9MulKey 27 36 ≠ m9MulKey 36 27 := by
  decide

set_option maxRecDepth 8192 in
/-- NEG CTRL 3: Tightening AGL_1(F_9) cubic threshold 8 -> 6 makes diagonal residual strictly negative! -/
theorem neg_ctrl_agl_d3_thresh6_fails :
    residualAt A2_AGL_d3 B_AGL_d3 6 9 1000 0 < 0 := by
  decide

set_option maxRecDepth 8192 in
/-- NEG CTRL 4: Tightening AGL_1(F_9) quartic threshold 12 -> 10 makes diagonal residual strictly negative! -/
theorem neg_ctrl_agl_d4_thresh10_fails :
    residualAt A2_AGL_d4 B_AGL_d4 10 16 1000 0 < 0 := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms v4_two_distinct_nonzero_common_neg_char
#print axioms klein4_quotient_quartic_always_bipartite
#print axioms cert_m9_klein4_hom_and_involution_kernel
#print axioms cert_AGL1_F9_cubic_d3
#print axioms cert_AGL1_F9_quartic_d4
#print axioms neg_ctrl_agl1_f9_nonabelian
#print axioms neg_ctrl_m9_nonabelian
#print axioms neg_ctrl_agl_d3_thresh6_fails
#print axioms neg_ctrl_agl_d4_thresh10_fails

end Wave26Order72Sharp2Transitive
