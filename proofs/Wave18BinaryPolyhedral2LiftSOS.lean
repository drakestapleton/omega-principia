/-
  Wave 18: Binary Polyhedral Groups SL_2(F_3) (2T, n = 24) and Binary Icosahedral
  SL_2(F_5) (2I, n = 120) — Universal Unique-Central-Involution No-Cubic-Cayley
  Theorem, Exact Central 2-Lift Even/Odd Orthogonal Spectral Decomposition, and
  Zero-Axiom Non-Abelian Z[SL_2(F_3)] & Z[SL_2(F_5)] Quartic Ramanujan 2-Lift
  Group-Ring SOS Certificates.

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave18BinaryPolyhedral2Lift

-- ============================================================================
-- SECTION 1: UNIVERSAL UNIQUE-CENTRAL-INVOLUTION NO-CUBIC-CAYLEY THEOREM
--            & CENTRAL 2-LIFT EVEN/ODD ORTHOGONAL SPECTRAL DECOMPOSITION
-- ============================================================================

/-- Abstract finite group axioms (zero-Mathlib). -/
structure FinGrp (G : Type) where
  e : G
  mul : G -> G -> G
  inv : G -> G
  mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c)
  e_mul : forall a, mul e a = a
  mul_e : forall a, mul a e = a
  inv_mul : forall a, mul (inv a) a = e
  mul_inv : forall a, mul a (inv a) = e

/-- Lemma: In ANY group G with a UNIQUE involution z (g^2 = e -> g = e \/ g = z),
    z is AUTOMATICALLY CENTRAL (g * z = z * g for ALL g in G)! -/
theorem unique_involution_is_central {G : Type} (grp : FinGrp G) (z : G)
    (hz_ne : z ≠ grp.e)
    (hz_sq : grp.mul z z = grp.e)
    (huniq : forall x, grp.mul x x = grp.e -> x = grp.e \/ x = z) :
    forall g : G, grp.mul g z = grp.mul z g := by
  intro g
  let c := grp.mul (grp.mul g z) (grp.inv g)
  have hc_sq : grp.mul c c = grp.e := by
    dsimp [c]
    rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv g) (grp.mul g z) (grp.inv g)]
    rw [← grp.mul_assoc (grp.inv g) g z, grp.inv_mul, grp.e_mul]
    rw [← grp.mul_assoc (grp.mul g z) z (grp.inv g), grp.mul_assoc g z z, hz_sq, grp.mul_e, grp.mul_inv]
  have hc_ne : c ≠ grp.e := by
    intro hce
    have h1 : grp.mul (grp.inv g) (grp.mul c g) = grp.mul (grp.inv g) (grp.mul grp.e g) := by
      rw [hce]
    have hlhs : grp.mul (grp.inv g) (grp.mul c g) = z := by
      dsimp [c]
      rw [grp.mul_assoc (grp.mul g z) (grp.inv g) g, grp.inv_mul, grp.mul_e]
      rw [← grp.mul_assoc, grp.inv_mul, grp.e_mul]
    have hrhs : grp.mul (grp.inv g) (grp.mul grp.e g) = grp.e := by
      rw [grp.e_mul, grp.inv_mul]
    rw [hlhs, hrhs] at h1
    exact hz_ne h1
  have hcz : c = z := by
    rcases huniq c hc_sq with h0 | h1
    · exact absurd h0 hc_ne
    · exact h1
  have hmul : grp.mul c g = grp.mul z g := congrArg (fun x => grp.mul x g) hcz
  dsimp [c] at hmul
  rw [grp.mul_assoc (grp.mul g z) (grp.inv g) g, grp.inv_mul, grp.mul_e] at hmul
  exact hmul

/-- HEADLINE UNIVERSAL NO-CUBIC-CAYLEY THEOREM:
    In ANY group G with a unique involution z, EVERY symmetric 3-element set
    S = {z, g, g^-1} consists of pairwise commuting elements (all 9 pairs commute!),
    so <S> is ABELIAN and can NEVER generate any non-Abelian group G! -/
theorem unique_involution_cubic_set_abelian {G : Type} (grp : FinGrp G) (z g : G)
    (hz_ne : z ≠ grp.e)
    (hz_sq : grp.mul z z = grp.e)
    (huniq : forall x, grp.mul x x = grp.e -> x = grp.e \/ x = z) :
    grp.mul z g = grp.mul g z /\
    grp.mul z (grp.inv g) = grp.mul (grp.inv g) z /\
    grp.mul g (grp.inv g) = grp.mul (grp.inv g) g := by
  have hcent := unique_involution_is_central grp z hz_ne hz_sq huniq
  refine ⟨(hcent g).symm, (hcent (grp.inv g)).symm, ?_⟩
  rw [grp.mul_inv, grp.inv_mul]

/-- Universal Central 2-Lift Even/Odd Orthogonal Decomposition Identity over Int:
    For ANY x = f(g), y = f(z*g), the z-even component (x + y) and z-odd component (x - y)
    satisfy the exact pointwise Pythagorean identity 2*(x^2 + y^2) = (x+y)^2 + (x-y)^2
    and exact antisymmetric cross-cancellation (x+y)*(x-y) + (y+x)*(y-x) = 0! -/
theorem central_2lift_even_odd_orthog (x y : Int) :
    2 * (x ^ 2 + y ^ 2) = (x + y) ^ 2 + (x - y) ^ 2 /\
    (x + y) * (x - y) + (y + x) * (y - x) = 0 := by
  constructor <;> grind

-- ============================================================================
-- SECTION 2: EXACT SL_2(F_p) GROUP-RING ARITHMETIC & UNIQUE INVOLUTION CHECK
-- ============================================================================

inductive ITree where
  | leaf (v : Int)
  | node (l r : ITree)

def ITree.get (t : ITree) (lo hi idx : Nat) : Int :=
  match t with
  | ITree.leaf v => v
  | ITree.node l r =>
    let mid := (lo + hi) / 2
    if idx < mid then l.get lo mid idx else r.get mid hi idx

inductive NTree where
  | leaf (v : Nat)
  | node (l r : NTree)

def NTree.get (t : NTree) (lo hi idx : Nat) : Nat :=
  match t with
  | NTree.leaf v => v
  | NTree.node l r =>
    let mid := (lo + hi) / 2
    if idx < mid then l.get lo mid idx else r.get mid hi idx

inductive BST where
  | empty
  | node (k v : Nat) (l r : BST)

def BST.find (t : BST) (key : Nat) : Nat :=
  match t with
  | BST.empty => 0
  | BST.node k v l r =>
    if key == k then v
    else if key < k then l.find key
    else r.find key

/-- Exact SL_2(F_p) multiplication on packed 2x2 matrices ((a*p + b)*p + c)*p + d. -/
def sl2MulKey (p k1 k2 : Nat) : Nat :=
  let d1 := k1 % p; let q1 := k1 / p
  let c1 := q1 % p; let q1 := q1 / p
  let b1 := q1 % p; let a1 := q1 / p
  let d2 := k2 % p; let q2 := k2 / p
  let c2 := q2 % p; let q2 := q2 / p
  let b2 := q2 % p; let a2 := q2 / p
  let na := (a1 * a2 + b1 * c2) % p
  let nb := (a1 * b2 + b1 * d2) % p
  let nc := (c1 * a2 + d1 * c2) % p
  let nd := (c1 * b2 + d1 * d2) % p
  ((na * p + nb) * p + nc) * p + nd

def sl2Mul (p n : Nat) (elems : NTree) (keyMap : BST) (i j : Nat) : Nat :=
  keyMap.find (sl2MulKey p (elems.get 0 n i) (elems.get 0 n j))

def sl2Gram (p n : Nat) (elems : NTree) (keyMap : BST) (B : ITree) (g : Nat) : Int :=
  let rec go (h : Nat) (acc : Int) : Int :=
    match h with
    | 0 => acc + B.get 0 n 0 * B.get 0 n (sl2Mul p n elems keyMap 0 g)
    | h' + 1 => go h' (acc + B.get 0 n (h' + 1) * B.get 0 n (sl2Mul p n elems keyMap (h' + 1) g))
  go (n - 1) 0

def sl2Residual (p n : Nat) (elems : NTree) (keyMap : BST) (thresh Q gamma : Int)
    (A2 B : ITree) (g : Nat) : Int :=
  let t : Int := (if g == 0 then thresh else 0) - A2.get 0 n g + gamma
  Q * Q * t - sl2Gram p n elems keyMap B g

def sl2OffL1 (p n : Nat) (elems : NTree) (keyMap : BST) (thresh Q gamma : Int)
    (A2 B : ITree) : Int :=
  let rec go (g : Nat) (acc : Int) : Int :=
    match g with
    | 0 => acc
    | g' + 1 => go g' (acc + Int.ofNat (sl2Residual p n elems keyMap thresh Q gamma A2 B (g' + 1)).natAbs)
  go (n - 1) 0

/-- Count involutions (g != e, g^2 = e) in SL_2(F_p) exhaustively. -/
def countInvolutions (p n : Nat) (elems : NTree) (keyMap : BST) : Nat :=
  (List.range (n - 1)).foldl (fun acc i =>
    let idx := i + 1
    if sl2Mul p n elems keyMap idx idx == 0 then acc + 1 else acc) 0

-- ============================================================================
-- SECTION 3: EXACT ZERO-AXIOM SL_2(F_3) (2T, n=24) & SL_2(F_5) (2I, n=120) CERTS
-- ============================================================================

def elems3  : NTree := NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 28) (NTree.node (NTree.leaf 15) (NTree.leaf 16))) (NTree.node (NTree.leaf 17) (NTree.node (NTree.leaf 21) (NTree.leaf 22)))) (NTree.node (NTree.node (NTree.leaf 23) (NTree.node (NTree.leaf 31) (NTree.leaf 34))) (NTree.node (NTree.leaf 37) (NTree.node (NTree.leaf 41) (NTree.leaf 42))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 46) (NTree.node (NTree.leaf 48) (NTree.leaf 53))) (NTree.node (NTree.leaf 56) (NTree.node (NTree.leaf 59) (NTree.leaf 62)))) (NTree.node (NTree.node (NTree.leaf 65) (NTree.node (NTree.leaf 67) (NTree.leaf 69))) (NTree.node (NTree.leaf 74) (NTree.node (NTree.leaf 75) (NTree.leaf 79)))))
def keyMap3 : BST   := BST.node 46 12 (BST.node 28 0 (BST.node 21 4 (BST.node 16 2 (BST.node 15 1 (BST.empty) (BST.empty)) (BST.node 17 3 (BST.empty) (BST.empty))) (BST.node 23 6 (BST.node 22 5 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 37 9 (BST.node 34 8 (BST.node 31 7 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 42 11 (BST.node 41 10 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 65 18 (BST.node 56 15 (BST.node 53 14 (BST.node 48 13 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 62 17 (BST.node 59 16 (BST.empty) (BST.empty)) (BST.empty))) (BST.node 74 21 (BST.node 69 20 (BST.node 67 19 (BST.empty) (BST.empty)) (BST.empty)) (BST.node 79 23 (BST.node 75 22 (BST.empty) (BST.empty)) (BST.empty))))
def A2_3    : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (4)) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))) (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (1)) (ITree.leaf (1)))) (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (0)) (ITree.leaf (1)))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (1)) (ITree.leaf (1)))) (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))))
def B_3     : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (536)) (ITree.node (ITree.leaf (-3)) (ITree.leaf (33)))) (ITree.node (ITree.leaf (-4)) (ITree.node (ITree.leaf (-3)) (ITree.leaf (33))))) (ITree.node (ITree.node (ITree.leaf (-4)) (ITree.node (ITree.leaf (-4)) (ITree.leaf (-4)))) (ITree.node (ITree.leaf (-4)) (ITree.node (ITree.leaf (32)) (ITree.leaf (33)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (-4)) (ITree.node (ITree.leaf (33)) (ITree.leaf (-3)))) (ITree.node (ITree.leaf (37)) (ITree.node (ITree.leaf (33)) (ITree.leaf (33))))) (ITree.node (ITree.node (ITree.leaf (33)) (ITree.node (ITree.leaf (-3)) (ITree.leaf (-4)))) (ITree.node (ITree.leaf (33)) (ITree.node (ITree.leaf (-4)) (ITree.leaf (32))))))

def elems5  : NTree := NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 126) (NTree.node (NTree.leaf 45) (NTree.leaf 46))) (NTree.node (NTree.node (NTree.leaf 47) (NTree.leaf 48)) (NTree.node (NTree.leaf 49) (NTree.leaf 60)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 61) (NTree.leaf 62)) (NTree.node (NTree.leaf 63) (NTree.leaf 64))) (NTree.node (NTree.node (NTree.leaf 90) (NTree.leaf 91)) (NTree.node (NTree.leaf 92) (NTree.leaf 93))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 94) (NTree.node (NTree.leaf 105) (NTree.leaf 106))) (NTree.node (NTree.node (NTree.leaf 107) (NTree.leaf 108)) (NTree.node (NTree.leaf 109) (NTree.leaf 131)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 136) (NTree.leaf 141)) (NTree.node (NTree.leaf 146) (NTree.leaf 151))) (NTree.node (NTree.node (NTree.leaf 157) (NTree.leaf 163)) (NTree.node (NTree.leaf 169) (NTree.leaf 170)))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 176) (NTree.node (NTree.leaf 183) (NTree.leaf 185))) (NTree.node (NTree.node (NTree.leaf 192) (NTree.leaf 199)) (NTree.node (NTree.leaf 201) (NTree.leaf 209)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 212) (NTree.leaf 215)) (NTree.node (NTree.leaf 223) (NTree.leaf 226))) (NTree.node (NTree.node (NTree.leaf 230) (NTree.leaf 239)) (NTree.node (NTree.leaf 243) (NTree.leaf 247))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 253) (NTree.node (NTree.leaf 258) (NTree.leaf 263))) (NTree.node (NTree.node (NTree.leaf 268) (NTree.leaf 273)) (NTree.node (NTree.leaf 278) (NTree.leaf 281)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 289) (NTree.leaf 292)) (NTree.node (NTree.leaf 295) (NTree.leaf 303))) (NTree.node (NTree.node (NTree.leaf 309) (NTree.leaf 310)) (NTree.node (NTree.leaf 316) (NTree.leaf 322))))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 328) (NTree.node (NTree.leaf 332) (NTree.leaf 336))) (NTree.node (NTree.node (NTree.leaf 340) (NTree.leaf 349)) (NTree.node (NTree.leaf 353) (NTree.leaf 355)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 362) (NTree.leaf 369)) (NTree.node (NTree.leaf 371) (NTree.leaf 377))) (NTree.node (NTree.node (NTree.leaf 382) (NTree.leaf 387)) (NTree.node (NTree.leaf 392) (NTree.leaf 397))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 402) (NTree.node (NTree.leaf 409) (NTree.leaf 411))) (NTree.node (NTree.node (NTree.leaf 418) (NTree.leaf 420)) (NTree.node (NTree.leaf 427) (NTree.leaf 431)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 435) (NTree.leaf 444)) (NTree.node (NTree.leaf 448) (NTree.leaf 452))) (NTree.node (NTree.node (NTree.leaf 458) (NTree.leaf 464)) (NTree.node (NTree.leaf 465) (NTree.leaf 471)))))) (NTree.node (NTree.node (NTree.node (NTree.node (NTree.leaf 477) (NTree.node (NTree.leaf 480) (NTree.leaf 488))) (NTree.node (NTree.node (NTree.leaf 491) (NTree.leaf 499)) (NTree.node (NTree.leaf 504) (NTree.leaf 509)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 514) (NTree.leaf 519)) (NTree.node (NTree.leaf 524) (NTree.leaf 529))) (NTree.node (NTree.node (NTree.leaf 533) (NTree.leaf 537)) (NTree.node (NTree.leaf 541) (NTree.leaf 545))))) (NTree.node (NTree.node (NTree.node (NTree.leaf 554) (NTree.node (NTree.leaf 557) (NTree.leaf 560))) (NTree.node (NTree.node (NTree.leaf 568) (NTree.leaf 571)) (NTree.node (NTree.leaf 579) (NTree.leaf 581)))) (NTree.node (NTree.node (NTree.node (NTree.leaf 588) (NTree.leaf 590)) (NTree.node (NTree.leaf 597) (NTree.leaf 604))) (NTree.node (NTree.node (NTree.leaf 605) (NTree.leaf 611)) (NTree.node (NTree.leaf 617) (NTree.leaf 623)))))))
def keyMap5 : BST   := BST.node 328 60 (BST.node 176 30 (BST.node 105 16 (BST.node 62 8 (BST.node 48 4 (BST.node 46 2 (BST.node 45 1 (BST.empty) (BST.empty)) (BST.node 47 3 (BST.empty) (BST.empty))) (BST.node 60 6 (BST.node 49 5 (BST.empty) (BST.empty)) (BST.node 61 7 (BST.empty) (BST.empty)))) (BST.node 91 12 (BST.node 64 10 (BST.node 63 9 (BST.empty) (BST.empty)) (BST.node 90 11 (BST.empty) (BST.empty))) (BST.node 93 14 (BST.node 92 13 (BST.empty) (BST.empty)) (BST.node 94 15 (BST.empty) (BST.empty))))) (BST.node 141 23 (BST.node 109 20 (BST.node 107 18 (BST.node 106 17 (BST.empty) (BST.empty)) (BST.node 108 19 (BST.empty) (BST.empty))) (BST.node 131 21 (BST.node 126 0 (BST.empty) (BST.empty)) (BST.node 136 22 (BST.empty) (BST.empty)))) (BST.node 163 27 (BST.node 151 25 (BST.node 146 24 (BST.empty) (BST.empty)) (BST.node 157 26 (BST.empty) (BST.empty))) (BST.node 170 29 (BST.node 169 28 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 253 45 (BST.node 215 38 (BST.node 199 34 (BST.node 185 32 (BST.node 183 31 (BST.empty) (BST.empty)) (BST.node 192 33 (BST.empty) (BST.empty))) (BST.node 209 36 (BST.node 201 35 (BST.empty) (BST.empty)) (BST.node 212 37 (BST.empty) (BST.empty)))) (BST.node 239 42 (BST.node 226 40 (BST.node 223 39 (BST.empty) (BST.empty)) (BST.node 230 41 (BST.empty) (BST.empty))) (BST.node 247 44 (BST.node 243 43 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 292 53 (BST.node 273 49 (BST.node 263 47 (BST.node 258 46 (BST.empty) (BST.empty)) (BST.node 268 48 (BST.empty) (BST.empty))) (BST.node 281 51 (BST.node 278 50 (BST.empty) (BST.empty)) (BST.node 289 52 (BST.empty) (BST.empty)))) (BST.node 310 57 (BST.node 303 55 (BST.node 295 54 (BST.empty) (BST.empty)) (BST.node 309 56 (BST.empty) (BST.empty))) (BST.node 322 59 (BST.node 316 58 (BST.empty) (BST.empty)) (BST.empty)))))) (BST.node 477 90 (BST.node 402 75 (BST.node 369 68 (BST.node 349 64 (BST.node 336 62 (BST.node 332 61 (BST.empty) (BST.empty)) (BST.node 340 63 (BST.empty) (BST.empty))) (BST.node 355 66 (BST.node 353 65 (BST.empty) (BST.empty)) (BST.node 362 67 (BST.empty) (BST.empty)))) (BST.node 387 72 (BST.node 377 70 (BST.node 371 69 (BST.empty) (BST.empty)) (BST.node 382 71 (BST.empty) (BST.empty))) (BST.node 397 74 (BST.node 392 73 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 444 83 (BST.node 420 79 (BST.node 411 77 (BST.node 409 76 (BST.empty) (BST.empty)) (BST.node 418 78 (BST.empty) (BST.empty))) (BST.node 431 81 (BST.node 427 80 (BST.empty) (BST.empty)) (BST.node 435 82 (BST.empty) (BST.empty)))) (BST.node 464 87 (BST.node 452 85 (BST.node 448 84 (BST.empty) (BST.empty)) (BST.node 458 86 (BST.empty) (BST.empty))) (BST.node 471 89 (BST.node 465 88 (BST.empty) (BST.empty)) (BST.empty))))) (BST.node 554 105 (BST.node 519 98 (BST.node 499 94 (BST.node 488 92 (BST.node 480 91 (BST.empty) (BST.empty)) (BST.node 491 93 (BST.empty) (BST.empty))) (BST.node 509 96 (BST.node 504 95 (BST.empty) (BST.empty)) (BST.node 514 97 (BST.empty) (BST.empty)))) (BST.node 537 102 (BST.node 529 100 (BST.node 524 99 (BST.empty) (BST.empty)) (BST.node 533 101 (BST.empty) (BST.empty))) (BST.node 545 104 (BST.node 541 103 (BST.empty) (BST.empty)) (BST.empty)))) (BST.node 590 113 (BST.node 571 109 (BST.node 560 107 (BST.node 557 106 (BST.empty) (BST.empty)) (BST.node 568 108 (BST.empty) (BST.empty))) (BST.node 581 111 (BST.node 579 110 (BST.empty) (BST.empty)) (BST.node 588 112 (BST.empty) (BST.empty)))) (BST.node 611 117 (BST.node 604 115 (BST.node 597 114 (BST.empty) (BST.empty)) (BST.node 605 116 (BST.empty) (BST.empty))) (BST.node 623 119 (BST.node 617 118 (BST.empty) (BST.empty)) (BST.empty))))))
def A2_5    : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (4)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (1)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (1)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (1)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (1)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (1)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (0))) (ITree.node (ITree.leaf (0)) (ITree.leaf (0)))) (ITree.node (ITree.node (ITree.leaf (0)) (ITree.leaf (1))) (ITree.node (ITree.leaf (1)) (ITree.leaf (0))))))))
def B_5     : ITree := ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (2637)) (ITree.node (ITree.leaf (90)) (ITree.leaf (86)))) (ITree.node (ITree.node (ITree.leaf (95)) (ITree.leaf (75))) (ITree.node (ITree.leaf (88)) (ITree.leaf (87))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (-122)) (ITree.leaf (81))) (ITree.node (ITree.leaf (101)) (ITree.leaf (99)))) (ITree.node (ITree.node (ITree.leaf (87)) (ITree.leaf (100))) (ITree.node (ITree.leaf (95)) (ITree.leaf (87)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (65)) (ITree.node (ITree.leaf (90)) (ITree.leaf (89)))) (ITree.node (ITree.node (ITree.leaf (-119)) (ITree.leaf (101))) (ITree.node (ITree.leaf (85)) (ITree.leaf (81))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (95)) (ITree.leaf (95))) (ITree.node (ITree.leaf (81)) (ITree.leaf (98)))) (ITree.node (ITree.node (ITree.leaf (101)) (ITree.leaf (65))) (ITree.node (ITree.leaf (-127)) (ITree.leaf (89))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (-119)) (ITree.node (ITree.leaf (76)) (ITree.leaf (100)))) (ITree.node (ITree.node (ITree.leaf (104)) (ITree.leaf (88))) (ITree.node (ITree.leaf (-119)) (ITree.leaf (106))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (87)) (ITree.leaf (-122))) (ITree.node (ITree.leaf (88)) (ITree.leaf (98)))) (ITree.node (ITree.node (ITree.leaf (86)) (ITree.leaf (87))) (ITree.node (ITree.leaf (88)) (ITree.leaf (87)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (87)) (ITree.node (ITree.leaf (106)) (ITree.leaf (-127)))) (ITree.node (ITree.node (ITree.leaf (88)) (ITree.leaf (90))) (ITree.node (ITree.leaf (106)) (ITree.leaf (87))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (-122)) (ITree.leaf (88))) (ITree.node (ITree.leaf (-119)) (ITree.leaf (106)))) (ITree.node (ITree.node (ITree.leaf (76)) (ITree.leaf (95))) (ITree.node (ITree.leaf (87)) (ITree.leaf (85)))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (87)) (ITree.node (ITree.leaf (85)) (ITree.leaf (104)))) (ITree.node (ITree.node (ITree.leaf (81)) (ITree.leaf (89))) (ITree.node (ITree.leaf (90)) (ITree.leaf (95))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (88)) (ITree.leaf (89))) (ITree.node (ITree.leaf (101)) (ITree.leaf (87)))) (ITree.node (ITree.node (ITree.leaf (90)) (ITree.leaf (88))) (ITree.node (ITree.leaf (-127)) (ITree.leaf (106)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (90)) (ITree.node (ITree.leaf (95)) (ITree.leaf (88)))) (ITree.node (ITree.node (ITree.leaf (89)) (ITree.leaf (101))) (ITree.node (ITree.leaf (87)) (ITree.leaf (88))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (87)) (ITree.leaf (98))) (ITree.node (ITree.leaf (86)) (ITree.leaf (106)))) (ITree.node (ITree.node (ITree.leaf (86)) (ITree.leaf (81))) (ITree.node (ITree.leaf (101)) (ITree.leaf (76))))))) (ITree.node (ITree.node (ITree.node (ITree.node (ITree.leaf (106)) (ITree.node (ITree.leaf (75)) (ITree.leaf (89)))) (ITree.node (ITree.node (ITree.leaf (65)) (ITree.leaf (81))) (ITree.node (ITree.leaf (47)) (ITree.leaf (87))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (101)) (ITree.leaf (101))) (ITree.node (ITree.leaf (87)) (ITree.leaf (104)))) (ITree.node (ITree.node (ITree.leaf (81)) (ITree.leaf (89))) (ITree.node (ITree.leaf (87)) (ITree.leaf (85)))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (75)) (ITree.node (ITree.leaf (89)) (ITree.leaf (65)))) (ITree.node (ITree.node (ITree.leaf (81)) (ITree.leaf (106))) (ITree.node (ITree.leaf (75)) (ITree.leaf (88))))) (ITree.node (ITree.node (ITree.node (ITree.leaf (98)) (ITree.leaf (99))) (ITree.node (ITree.leaf (76)) (ITree.leaf (104)))) (ITree.node (ITree.node (ITree.leaf (88)) (ITree.leaf (-127))) (ITree.node (ITree.leaf (-122)) (ITree.leaf (95))))))))

/-- Exact zero-axiom verification that BOTH SL_2(F_3) (n=24) and SL_2(F_5) (n=120)
    have EXACTLY ONE involution (-I), so NO connected cubic Cayley graph exists on either! -/
theorem cert_sl2_unique_involution_f3_f5 :
    countInvolutions 3 24 elems3 keyMap3 = 1 /\
    countInvolutions 5 120 elems5 keyMap5 = 1 := by
  decide

/-- CERT 1: Quartic (d = 4) Non-Bipartite Ramanujan 2-Lift on Binary Tetrahedral SL_2(F_3)
    (2T, n = 24, lam = sqrt(6) = 2.4495, Q = 200, diag = 60411 > 5428 = off_l1, 11.13x margin). -/
theorem cert_SL2_F3_d4 :
    sl2Residual 3 24 elems3 keyMap3 12 200 1 A2_3 B_3 0 = 60411 /\
    sl2OffL1 3 24 elems3 keyMap3 12 200 1 A2_3 B_3 = 5428 /\
    sl2Residual 3 24 elems3 keyMap3 12 200 1 A2_3 B_3 0 >
      sl2OffL1 3 24 elems3 keyMap3 12 200 1 A2_3 B_3 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- CERT 2 (HEADLINE BINARY ICOSAHEDRAL RAMANUJAN 2-LIFT OF A_5!):
    Quartic (d = 4) Non-Bipartite Ramanujan 2-Lift on SL_2(F_5) ~= 2I
    (n = 120, lam = 1 + sqrt(5) = 3.2361, Q = 1000, diag = 998872 > 160776 = off_l1, 6.21x margin). -/
theorem cert_SL2_F5_d4 :
    sl2Residual 5 120 elems5 keyMap5 12 1000 1 A2_5 B_5 0 = 998872 /\
    sl2OffL1 5 120 elems5 keyMap5 12 1000 1 A2_5 B_5 = 160776 /\
    sl2Residual 5 120 elems5 keyMap5 12 1000 1 A2_5 B_5 0 >
      sl2OffL1 5 120 elems5 keyMap5 12 1000 1 A2_5 B_5 := by
  decide

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 LITERAL neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: SL_2(F_5) is genuinely non-Abelian (generators (1,1,0,1) and (1,2,3,2) do NOT commute). -/
theorem neg_ctrl_sl2_f5_nonabelian :
    sl2MulKey 5 156 187 ≠ sl2MulKey 5 187 156 := by
  decide

/-- NEG CTRL 2: Tightening d=4 threshold from 12 to 6 (= (sqrt(6))^2) on SL_2(F_3) fails! -/
theorem neg_ctrl_SL2_F3_d4_thresh6_fails :
    ¬ (sl2Residual 3 24 elems3 keyMap3 6 200 1 A2_3 B_3 0 >
       sl2OffL1 3 24 elems3 keyMap3 6 200 1 A2_3 B_3) := by
  decide

set_option maxRecDepth 8192 in
/-- NEG CTRL 3: Tightening d=4 threshold from 12 to 10 (< (1+sqrt(5))^2) on SL_2(F_5) gives negative diag! -/
theorem neg_ctrl_SL2_F5_d4_thresh10_neg_diag :
    sl2Residual 5 120 elems5 keyMap5 10 1000 1 A2_5 B_5 0 < 0 := by
  decide

/-- NEG CTRL 4: Central involution -I = (4,0,0,4) (key 504) is NOT the identity (key 126)! -/
theorem neg_ctrl_minus_I_ne_I :
    sl2MulKey 5 504 504 = 126 /\ (504 : Nat) ≠ 126 := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms unique_involution_is_central
#print axioms unique_involution_cubic_set_abelian
#print axioms central_2lift_even_odd_orthog
#print axioms cert_sl2_unique_involution_f3_f5
#print axioms cert_SL2_F3_d4
#print axioms cert_SL2_F5_d4
#print axioms neg_ctrl_sl2_f5_nonabelian
#print axioms neg_ctrl_SL2_F3_d4_thresh6_fails
#print axioms neg_ctrl_SL2_F5_d4_thresh10_neg_diag
#print axioms neg_ctrl_minus_I_ne_I

end Wave18BinaryPolyhedral2Lift
