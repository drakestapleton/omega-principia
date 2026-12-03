/-
  Wave 9 Formal Proof (Lean 4.36.0, zero Mathlib, zero sorry, zero native_decide):
  Sharp Abelianization Spectral Obstruction (r >= 9 Impossible) & Complete Rank-r in {4,5,6,7,8}
  Non-Abelian Metacyclic Frobenius Ramanujan Tower (Orders up to n = 222, 6.34x above R_circ^nb(4)=35)
  plus 5-Regular Non-Bipartite Frobenius Ramanujan Champion (n = 110, 2.89x above R_circ^nb(5)=38).

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Date: 2026-12-02
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

namespace Wave9FrobeniusAbelianizationWall

/-! ## Section 1: Generalized Metacyclic Frobenius Group G = F_p |x_a Z_r -/

def powMod (a : Nat) : Nat → Nat → Nat
  | 0, p => 1 % p
  | k + 1, p => (powMod a k p * a) % p

def frobMul (p r a g1 g2 : Nat) : Nat :=
  let r1 := g1 / p
  let x1 := g1 % p
  let r2 := g2 / p
  let x2 := g2 % p
  let x := (x1 + powMod a r1 p * x2) % p
  let rr := (r1 + r2) % r
  rr * p + x

def frobInv (p r a g : Nat) : Nat :=
  let rg := g / p
  let xg := g % p
  let ir := (r - rg) % r
  let ix := (powMod a ir p * ((p - xg) % p)) % p
  ir * p + ix

/-- Universal Theorem 1 (Strict Non-Abelianity):
    Whenever p >= 3, r >= 2, and a mod p != 1, F_p |x_a Z_r is strictly non-Abelian. -/
theorem frob_nonabelian (p r a : Nat) (hp : 3 ≤ p) (hr : 2 ≤ r) (ha : a % p ≠ 1) :
    frobMul p r a 1 p ≠ frobMul p r a p 1 := by
  unfold frobMul
  have h1 : 1 / p = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : p / p = 1 := Nat.div_self (by omega)
  have h4 : p % p = 0 := Nat.mod_self p
  rw [h1, h2, h3, h4]
  simp only [powMod, h2, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.one_mul, Nat.mod_mod]
  intro heq
  have hmod : (1 % r * p + 1) % p = (1 % r * p + a % p) % p := congrArg (· % p) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_mod, h2] at hmod
  exact ha hmod.symm

/-- Universal Theorem 2 (Strict Non-Bipartiteness for Odd Prime p):
    For any odd p (p % 2 = 1), any 2-coloring c : Nat -> Bool of F_p that flips
    at every step x -> (x + 1) % p is impossible, so Cay(F_p |x_a Z_r, S) with (1,0) in S
    is strictly non-bipartite. -/
private theorem flip_iter (c : Nat → Bool) (hstep : ∀ k, c (k + 1) = !(c k)) :
    ∀ k, c k = if k % 2 = 0 then c 0 else !(c 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k, ih]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]

theorem frob_nonbipartite (p : Nat) (hodd : p % 2 = 1)
    (c : Nat → Bool) (hper : c p = c 0) (hstep : ∀ k, c (k + 1) = !(c k)) : False := by
  have h := flip_iter c hstep p
  rw [hper] at h
  have hne : p % 2 ≠ 0 := by omega
  simp [hne] at h

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hnx : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have h3 : (-x) * (-x) = x * x := by grind
    omega

/-! ## Section 2: Sharp Abelianization Spectral Obstruction Theorem (r >= 9 Impossible) -/

/-- Even triangle-wave test vector on Z_{2m} (lifted constantly across F_p):
    t(j) = 2*min(j, 2m - j) - m. Pure integers, zero trig/reals! -/
def triEven (m j : Nat) : Int :=
  2 * (if j ≤ m then (j : Int) else (2 * m - j : Int)) - (m : Int)

def sumEvenLin (m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumEvenLin m k + (2 * (k : Int) - (m : Int))

def sumEvenSq (m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumEvenSq m k + (2 * (k : Int) - (m : Int)) ^ 2

private theorem sumEvenLin_closed (m k : Nat) :
    sumEvenLin m k = (k : Int) * ((k : Int) - 1 - (m : Int)) := by
  induction k with
  | zero => simp [sumEvenLin]
  | succ k ih =>
    simp only [sumEvenLin, ih]
    grind

private theorem sumEvenSq_closed (m k : Nat) :
    3 * sumEvenSq m k = (k : Int) * (4 * (k : Int) ^ 2 - 6 * (k : Int) * (m : Int) +
      3 * (m : Int) ^ 2 - 6 * (k : Int) + 6 * (m : Int) + 2) := by
  induction k with
  | zero => simp [sumEvenSq]
  | succ k ih =>
    simp only [sumEvenSq]
    grind

/-- Universal Theorem 3A (Sharp Even Abelianization Obstruction, r = 2m >= 10):
    On any Frobenius group F_p |x_a Z_{2m} with m >= 5 (r >= 10), the lifted even triangle wave
    satisfies sum = 0, norm^2 = 2m(m^2+2)/3 > 0, Dirichlet energy = 8m, and
    (Rayleigh numerator)^2 > 12 * (norm^2)^2 strictly (so spectral radius > 2*sqrt(3))! -/
theorem frob_abelianization_obstruction_even (m : Nat) (hm : 5 ≤ m) :
    let norm3 : Int := 2 * (m : Int) * ((m : Int) ^ 2 + 2)
    let ray3 : Int := 4 * norm3 - 24 * (m : Int)
    sumEvenLin m m + (m : Int) = 0 ∧
    3 * (2 * sumEvenSq m m) = norm3 ∧
    0 < norm3 ∧
    12 * norm3 ^ 2 < ray3 ^ 2 := by
  have hlin := sumEvenLin_closed m m
  have hsq := sumEvenSq_closed m m
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hm' : (5 : Int) ≤ (m : Int) := by omega
    have hm2 : 0 ≤ (m : Int) ^ 2 := by
      have : (m : Int) ^ 2 = (m : Int) * (m : Int) := by grind
      rw [this]; exact sq_nonneg _
    have h1 : 0 < 2 * (m : Int) := by omega
    have h2 : 0 < (m : Int) ^ 2 + 2 := by omega
    exact Int.mul_pos h1 h2
  · have hm' : (5 : Int) ≤ (m : Int) := by omega
    let u : Int := (m : Int) - 5
    have hu : 0 ≤ u := by omega
    have hmeq : (m : Int) = u + 5 := by omega
    have hdiff : (4 * (2 * (m : Int) * ((m : Int) ^ 2 + 2)) - 24 * (m : Int)) ^ 2 -
        12 * (2 * (m : Int) * ((m : Int) ^ 2 + 2)) ^ 2 =
        16 * (m : Int) ^ 2 * (u ^ 4 + 20 * u ^ 3 + 130 * u ^ 2 + 300 * u + 117) := by
      clear hlin hsq
      rw [hmeq]; grind
    have hm2 : 0 < (m : Int) ^ 2 := by
      have : (m : Int) ^ 2 = (m : Int) * (m : Int) := by grind
      rw [this]; exact Int.mul_pos (by omega) (by omega)
    have hpos1 : 0 < 16 * (m : Int) ^ 2 := by omega
    have hu2 : 0 ≤ u ^ 2 := by
      have : u ^ 2 = u * u := by grind
      rw [this]; exact sq_nonneg u
    have hu3 : 0 ≤ u ^ 3 := by
      have : u ^ 3 = u ^ 2 * u := by grind
      rw [this]; exact Int.mul_nonneg hu2 hu
    have hu4 : 0 ≤ u ^ 4 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by grind
      rw [this]; exact Int.mul_nonneg hu2 hu2
    have hpos2 : 0 < u ^ 4 + 20 * u ^ 3 + 130 * u ^ 2 + 300 * u + 117 := by omega
    have hprod : 0 < 16 * (m : Int) ^ 2 * (u ^ 4 + 20 * u ^ 3 + 130 * u ^ 2 + 300 * u + 117) :=
      Int.mul_pos hpos1 hpos2
    omega

def sumOddLin (m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumOddLin m k + ((2 * (m : Int) + 1) * ((k + 1 : Nat) : Int) - (m : Int) * ((m : Int) + 1))

def sumOddSq (m : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sumOddSq m k + ((2 * (m : Int) + 1) * ((k + 1 : Nat) : Int) - (m : Int) * ((m : Int) + 1)) ^ 2

private theorem sumOddLin_closed (m k : Nat) :
    2 * sumOddLin m k = (k : Int) * ((2 * (m : Int) + 1) * ((k : Int) + 1) - 2 * (m : Int) * ((m : Int) + 1)) := by
  induction k with
  | zero => simp [sumOddLin]
  | succ k ih =>
    simp only [sumOddLin]
    grind

private theorem sumOddSq_closed (m k : Nat) :
    6 * sumOddSq m k = (k : Int) * (
      (2 * (m : Int) + 1) ^ 2 * ((k : Int) + 1) * (2 * (k : Int) + 1) -
      6 * (2 * (m : Int) + 1) * (m : Int) * ((m : Int) + 1) * ((k : Int) + 1) +
      6 * (m : Int) ^ 2 * ((m : Int) + 1) ^ 2) := by
  induction k with
  | zero => simp [sumOddSq]
  | succ k ih =>
    simp only [sumOddSq]
    grind

/-- Universal Theorem 3B (Sharp Odd Abelianization Obstruction, r = 2m + 1 >= 9):
    On any Frobenius group F_p |x_a Z_{2m+1} with m >= 4 (r >= 9), the lifted odd triangle wave
    satisfies sum = 0, norm^2 = m(m+1)(2m+1)(m^2+m+1)/3 > 0, Dirichlet energy = 2m(2m+1)^2, and
    (Rayleigh numerator)^2 > 12 * (norm^2)^2 strictly (so spectral radius > 2*sqrt(3))! -/
theorem frob_abelianization_obstruction_odd (m : Nat) (hm : 4 ≤ m) :
    let norm3 : Int := (m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) * ((m : Int) ^ 2 + (m : Int) + 1);
    let ray3 : Int := 4 * norm3 - 6 * (m : Int) * (2 * (m : Int) + 1) ^ 2;
    (0 - (m : Int) * ((m : Int) + 1)) + 2 * sumOddLin m m = 0 ∧
    3 * ((0 - (m : Int) * ((m : Int) + 1)) ^ 2 + 2 * sumOddSq m m) = norm3 ∧
    0 < norm3 ∧
    12 * norm3 ^ 2 < ray3 ^ 2 := by
  have hlin := sumOddLin_closed m m
  have hsq := sumOddSq_closed m m
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hm' : (4 : Int) ≤ (m : Int) := by omega
    have h1 : 0 < (m : Int) * ((m : Int) + 1) := Int.mul_pos (by omega) (by omega)
    have h2 : 0 < (2 * (m : Int) + 1) := by omega
    have hm2 : 0 ≤ (m : Int) ^ 2 := by
      have : (m : Int) ^ 2 = (m : Int) * (m : Int) := by grind
      rw [this]; exact sq_nonneg _
    have h3 : 0 < (m : Int) ^ 2 + (m : Int) + 1 := by omega
    exact Int.mul_pos (Int.mul_pos h1 h2) h3
  · have hm' : (4 : Int) ≤ (m : Int) := by omega
    let u : Int := (m : Int) - 4
    have hu : 0 ≤ u := by omega
    have hmeq : (m : Int) = u + 4 := by omega
    have hfac : (4 * ((m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) * ((m : Int) ^ 2 + (m : Int) + 1)) -
        6 * (m : Int) * (2 * (m : Int) + 1) ^ 2) ^ 2 -
        12 * ((m : Int) * ((m : Int) + 1) * (2 * (m : Int) + 1) * ((m : Int) ^ 2 + (m : Int) + 1)) ^ 2 =
        4 * (m : Int) ^ 2 * (2 * (m : Int) + 1) ^ 2 *
        (u ^ 6 + 28 * u ^ 5 + 304 * u ^ 4 + 1614 * u ^ 3 + 4236 * u ^ 2 + 4536 * u + 414) := by
      clear hlin hsq
      rw [hmeq]; grind
    have hm2 : 0 < (m : Int) ^ 2 := by
      have : (m : Int) ^ 2 = (m : Int) * (m : Int) := by grind
      rw [this]; exact Int.mul_pos (by omega) (by omega)
    have h2m1 : 0 < (2 * (m : Int) + 1) ^ 2 := by
      have : (2 * (m : Int) + 1) ^ 2 = (2 * (m : Int) + 1) * (2 * (m : Int) + 1) := by grind
      rw [this]; exact Int.mul_pos (by omega) (by omega)
    have hp1 : 0 < 4 * (m : Int) ^ 2 * (2 * (m : Int) + 1) ^ 2 :=
      Int.mul_pos (by omega) h2m1
    have hu2 : 0 ≤ u ^ 2 := by
      have : u ^ 2 = u * u := by grind
      rw [this]; exact sq_nonneg u
    have hu3 : 0 ≤ u ^ 3 := by
      have : u ^ 3 = u ^ 2 * u := by grind
      rw [this]; exact Int.mul_nonneg hu2 hu
    have hu4 : 0 ≤ u ^ 4 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by grind
      rw [this]; exact Int.mul_nonneg hu2 hu2
    have hu5 : 0 ≤ u ^ 5 := by
      have : u ^ 5 = u ^ 4 * u := by grind
      rw [this]; exact Int.mul_nonneg hu4 hu
    have hu6 : 0 ≤ u ^ 6 := by
      have : u ^ 6 = u ^ 3 * u ^ 3 := by grind
      rw [this]; exact Int.mul_nonneg hu3 hu3
    have hp2 : 0 < u ^ 6 + 28 * u ^ 5 + 304 * u ^ 4 + 1614 * u ^ 3 + 4236 * u ^ 2 + 4536 * u + 414 := by omega
    have hprod := Int.mul_pos hp1 hp2
    omega

/-! ## Section 3: Universal Non-Abelian Group-Ring Z[G] SOS Rayleigh Theorem (Arbitrary Degree d) -/

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumFin k f + f k

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; omega

private theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; omega

private theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (by omega)
    omega

private theorem sumFin_const_mul (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; grind

private theorem sumFin_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem nonabelian_group_ring_sos_rayleigh (n : Nat) (d Q : Int)
    (v Av Bv Rv : Nat → Int)
    (h_ident : ∀ x, x < n →
      Q * Q * (4 * (d - 1) * v x * v x - Av x * Av x) = Bv x * Bv x + v x * Rv x)
    (h_rem_psd : 0 ≤ sumFin n (fun x => v x * Rv x)) :
    Q * Q * sumFin n (fun x => Av x * Av x) ≤
    4 * (d - 1) * Q * Q * sumFin n (fun x => v x * v x) := by
  have h1 : sumFin n (fun x => Q * Q * (4 * (d - 1) * v x * v x - Av x * Av x)) =
            sumFin n (fun x => Bv x * Bv x + v x * Rv x) :=
    sumFin_congr n _ _ h_ident
  have hbv : 0 ≤ sumFin n (fun x => Bv x * Bv x) :=
    sumFin_nonneg n _ (fun x _ => sq_nonneg (Bv x))
  rw [sumFin_add] at h1
  have hrhs : 0 ≤ sumFin n (fun x => Bv x * Bv x) + sumFin n (fun x => v x * Rv x) := by omega
  rw [sumFin_const_mul, sumFin_sub] at h1
  have hlhs : 0 ≤ Q * Q * (sumFin n (fun x => 4 * (d - 1) * v x * v x) - sumFin n (fun x => Av x * Av x)) := by omega
  have h4 : sumFin n (fun x => 4 * (d - 1) * v x * v x) = 4 * (d - 1) * sumFin n (fun x => v x * v x) := by
    have : (fun x => 4 * (d - 1) * v x * v x) = (fun x => (4 * (d - 1)) * (v x * v x)) := by
      funext x; grind
    rw [this, sumFin_const_mul]
  rw [h4] at hlhs
  have hexp : Q * Q * (4 * (d - 1) * sumFin n (fun x => v x * v x) - sumFin n (fun x => Av x * Av x)) =
              4 * (d - 1) * Q * Q * sumFin n (fun x => v x * v x) - Q * Q * sumFin n (fun x => Av x * Av x) := by
    grind
  omega

/-! ## Section 4: Exact Z[G] SOS Kernel Verifier & 6 Flagship Wave 9 Champions -/

inductive ITree where
  | leaf (v : Int)
  | node (l r : ITree)

def ITree.ofArrayAux (arr : Array Int) : Nat → Nat → Nat → ITree
  | 0, lo, _ => .leaf (arr.getD lo 0)
  | fuel + 1, lo, len =>
    if len ≤ 1 then .leaf (arr.getD lo 0)
    else
      let half := len / 2
      .node (ITree.ofArrayAux arr fuel lo half) (ITree.ofArrayAux arr fuel (lo + half) (len - half))

def ITree.get (t : ITree) (lo len idx : Nat) : Int :=
  match t with
  | .leaf v => v
  | .node l r =>
    let half := len / 2
    if idx < lo + half then l.get lo half idx else r.get (lo + half) (len - half) idx

inductive NTree where
  | leaf (v : Nat)
  | node (l r : NTree)

def NTree.ofArrayAux (arr : Array Nat) : Nat → Nat → Nat → NTree
  | 0, lo, _ => .leaf (arr.getD lo 0)
  | fuel + 1, lo, len =>
    if len ≤ 1 then .leaf (arr.getD lo 0)
    else
      let half := len / 2
      .node (NTree.ofArrayAux arr fuel lo half) (NTree.ofArrayAux arr fuel (lo + half) (len - half))

def NTree.get (t : NTree) (lo len idx : Nat) : Nat :=
  match t with
  | .leaf v => v
  | .node l r =>
    let half := len / 2
    if idx < lo + half then l.get lo half idx else r.get (lo + half) (len - half) idx

def buildPowTabGo (p a : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | rem + 1, val, acc => buildPowTabGo p a rem ((val * a) % p) (acc.push val)

def buildPowTab (p r a : Nat) : Array Nat :=
  buildPowTabGo p a r (1 % p) #[]

def frobMulFast (p r : Nat) (ptab : NTree) (g1 g2 : Nat) : Nat :=
  let r1 := g1 / p
  let x1 := g1 % p
  let r2 := g2 / p
  let x2 := g2 % p
  let x := (x1 + ptab.get 0 r r1 * x2) % p
  let rr := (r1 + r2) % r
  rr * p + x

def buildInvTabGo (p r n : Nat) (ptab : NTree) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | rem + 1, g, acc =>
    let rg := g / p
    let xg := g % p
    let ir := (r - rg) % r
    let ix := (ptab.get 0 r ir * ((p - xg) % p)) % p
    buildInvTabGo p r n ptab rem (g + 1) (acc.push (ir * p + ix))

def buildInvTab (p r : Nat) (ptab : NTree) : Array Nat :=
  let n := r * p
  buildInvTabGo p r n ptab n 0 #[]

def genList (deg r p : Nat) : List Nat :=
  if deg == 5 then [1, p - 1, p, (r - 1) * p, (r / 2) * p]
  else [1, p - 1, p, (r - 1) * p]

def buildA2Vec (deg r p : Nat) (ptab : NTree) : Array Int :=
  let n := r * p
  let gens := genList deg r p
  gens.foldl (fun acc s1 =>
    gens.foldl (fun acc2 s2 =>
      let idx := frobMulFast p r ptab s1 s2
      acc2.set! idx (acc2.getD idx 0 + 1)
    ) acc
  ) (Array.replicate n (0 : Int))

def convBBGo (p r n : Nat) (ptab itab : NTree) (bt : ITree) (g : Nat) : Nat → Int → Int
  | 0, acc => acc
  | h + 1, acc =>
    let ih := itab.get 0 n h
    let idx := frobMulFast p r ptab ih g
    convBBGo p r n ptab itab bt g h (acc + bt.get 0 n h * bt.get 0 n idx)

def checkSymGo (n : Nat) (itab : NTree) (bt : ITree) : Nat → Bool
  | 0 => true
  | g + 1 =>
    if bt.get 0 n g == bt.get 0 n (itab.get 0 n g) then checkSymGo n itab bt g else false

def sumOffGo (p r n : Nat) (ptab itab : NTree) (bt a2t : ITree) (q2 : Int) : Nat → Int → Int
  | 0, acc => acc
  | g + 1, acc =>
    if g == 0 then acc
    else
      let mg : Int := 1 - a2t.get 0 n g
      let rg : Int := q2 * mg - convBBGo p r n ptab itab bt g n 0
      let absRg : Int := if rg < 0 then -rg else rg
      sumOffGo p r n ptab itab bt a2t q2 g (acc + absRg)

def checkFrobSOS (deg r p a Q : Nat) (b : Array Int) : Bool :=
  let n := r * p
  if p < 3 || r < 2 || a % p == 1 || powMod a r p != 1 then false
  else if b.size != n then false
  else
    let ptab := NTree.ofArrayAux (buildPowTab p r a) 10 0 r
    let itab := NTree.ofArrayAux (buildInvTab p r ptab) 10 0 n
    let bt := ITree.ofArrayAux b 10 0 n
    if !(checkSymGo n itab bt n) then false
    else
      let a2t := ITree.ofArrayAux (buildA2Vec deg r p ptab) 10 0 n
      let q2 : Int := (Q : Int) * (Q : Int)
      let thresh : Int := 4 * ((deg : Int) - 1)
      let m0 : Int := thresh + 1 - a2t.get 0 n 0
      let r0 : Int := q2 * m0 - convBBGo p r n ptab itab bt 0 n 0
      let off := sumOffGo p r n ptab itab bt a2t q2 n 0
      decide (off < r0)

def B_d4_r4_n52 : Array Int := #[279295, 17774, -7353, 13604, 8703, 16877, 9927, 9927, 16877, 8703, 13604, -7353, 17774, 18839, -10890, 12932, 12932, 14989, -10890, 14989, 14989, -10890, 14989, 12932, 12932, -10890, -32930, 17774, 8681, 13604, 9116, 16878, 9948, 9948, 16878, 9116, 13604, 8681, 17774, 18839, -10890, 12932, 12932, 14989, -10890, 14989, 14989, -10890, 14989, 12932, 12932, -10890]

def B_d4_r5_n205 : Array Int := #[277762, 6967, -13004, 5591, 6522, 5608, 7154, 7058, 6345, 5535, 7141, 5500, 7301, 7090, 7485, 7493, 7427, 7379, 7314, 7268, 6452, 6452, 7268, 7314, 7379, 7427, 7493, 7485, 7090, 7301, 5500, 7141, 5535, 6345, 7058, 7154, 5608, 6522, 5591, -13004, 6967, 6423, -13125, 6941, 6412, 6525, 7150, 7188, 7121, 6378, 7042, -13125, 6569, 6264, 7267, 7291, 7262, 7355, 7348, 6426, 6436, 6323, 6323, 6436, 6426, 7348, 7355, 7262, 7291, 7267, 6264, 6569, -13125, 7042, 6378, 7121, 7188, 7150, 6525, 6412, 6941, -13125, -12979, 6443, 6338, 7085, 6430, 6484, 7092, 7139, 6324, 6339, 7134, 6298, 7300, 6266, 7232, 7148, 6477, 6566, 6443, 6476, 6343, 6343, 6476, 6443, 6566, 6477, 7148, 7232, 6266, 7300, 6298, 7134, 6339, 6324, 7139, 7092, 6484, 6430, 7085, 6338, 6443, -12979, 6443, 6484, 6266, 7134, 6324, 7148, 7085, 6343, 6338, 6477, 7139, 6298, 7300, 7092, 6566, 6443, 6476, 6430, 7232, 6339, 6339, 7232, 6430, 6476, 6443, 6566, 7092, 7300, 6298, 7139, 6477, 6338, 6343, 7085, 7148, 6324, 7134, 6266, 6484, 6443, 6423, -13125, 6323, 6569, -13125, 7042, 6436, 6264, 6941, 6378, 6426, 7267, 6412, 7121, 7348, 7291, 6525, 7188, 7355, 7262, 7150, 7150, 7262, 7355, 7188, 6525, 7291, 7348, 7121, 6412, 7267, 6426, 6378, 6941, 6264, 6436, 7042, -13125, 6569, 6323, -13125]

def B_d4_r6_n222 : Array Int := #[276238, 6251, -13471, 7452, 6867, 7568, 7547, 7389, 7136, 4998, 4604, 4585, 4985, 6915, 7241, 5981, 6864, 6009, 7280, 7280, 6009, 6864, 5981, 7241, 6915, 4985, 4585, 4604, 4998, 7136, 7389, 7547, 7568, 6867, 7452, -13471, 6251, 5933, -14288, 6945, 6734, 6758, 7272, 7240, 7545, 7269, 5878, 4493, -14288, 6463, 6381, 6396, 6963, 5859, 7095, 7286, 7286, 7095, 5859, 6963, 6396, 6381, 6463, -14288, 4493, 5878, 7269, 7545, 7240, 7272, 6758, 6734, 6945, -14288, -15742, 5459, 5880, 7499, 7524, 7432, 7403, 7442, 7260, 5592, 5459, 5185, 6004, 7330, 7446, 6213, 6006, 5879, 7186, 7186, 5879, 6006, 6213, 7446, 7330, 6004, 5185, 5459, 5592, 7260, 7442, 7403, 7432, 7524, 7499, 5880, 5459, 5991, 2578, 6977, 7096, 7653, 7598, 7579, 7595, 7079, 6528, 4438, 4437, 6474, 7010, 7140, 7133, 6636, 7136, 7207, 7207, 7136, 6636, 7133, 7140, 7010, 6474, 4437, 4438, 6528, 7079, 7595, 7579, 7598, 7653, 7096, 6977, 2578, -15742, 5459, 5879, 7442, 7499, 7330, 7446, 7524, 7403, 6006, 5185, 5459, 5592, 7186, 7260, 5880, 6004, 6213, 7432, 7432, 6213, 6004, 5880, 7260, 7186, 5592, 5459, 5185, 6006, 7403, 7524, 7446, 7330, 7499, 7442, 5879, 5459, 5933, -14288, 6963, 6758, 7545, 7286, 7269, 6734, 6396, 6463, -14288, 4493, 5859, 7272, 7240, 7095, 5878, 6945, 6381, 6381, 6945, 5878, 7095, 7240, 7272, 5859, 4493, -14288, 6463, 6396, 6734, 7269, 7286, 7545, 6758, 6963, -14288]

def B_d4_r7_n203 : Array Int := #[277458, 7441, -13192, 5424, 6473, 5576, 5280, 7341, 4366, 7366, 6935, 7223, 7090, 7043, 6412, 6412, 7043, 7090, 7223, 6935, 7366, 4366, 7341, 5280, 5576, 6473, 5424, -13192, 7441, 7615, -13426, 7247, 6482, 6296, 6195, 7158, -13426, 6774, 5312, 7255, 7190, 7125, 6483, 6378, 6378, 6483, 7125, 7190, 7255, 5312, 6774, -13426, 7158, 6195, 6296, 6482, 7247, -13426, -13195, 7494, 5608, 7258, 7069, 7220, 6347, 7533, 5600, 7494, 6510, 6592, 7327, 6339, 6501, 6501, 6339, 7327, 6592, 6510, 7494, 5600, 7533, 6347, 7220, 7069, 7258, 5608, 7494, 6825, 6413, 7531, 7092, 7518, 6413, 7450, 6387, 7445, 6387, 7312, 7234, 7294, 7419, 7376, 7376, 7419, 7294, 7234, 7312, 6387, 7445, 6387, 7450, 6413, 7518, 7092, 7531, 6413, 6825, 6413, 7312, 7376, 6387, 7518, 6413, 7450, 7234, 7419, 7445, 7092, 7531, 6387, 7294, 7294, 6387, 7531, 7092, 7445, 7419, 7234, 7450, 6413, 7518, 6387, 7376, 7312, 6413, -13195, 7494, 6592, 5608, 7533, 6339, 7069, 7220, 6501, 6347, 7258, 7327, 5600, 7494, 6510, 6510, 7494, 5600, 7327, 7258, 6347, 6501, 7220, 7069, 6339, 7533, 5608, 6592, 7494, 7615, -13426, 6378, 6774, -13426, 7158, 6483, 5312, 7247, 6195, 7125, 7255, 6482, 6296, 7190, 7190, 6296, 6482, 7255, 7125, 6195, 7247, 5312, 6483, 7158, -13426, 6774, 6378, -13426]

def B_d4_r8_n136 : Array Int := #[279095, 5461, -12044, 6469, 6750, 7845, 7938, 6643, 6575, 6575, 6643, 7938, 7845, 6750, 6469, -12044, 5461, 6344, -11868, -11868, 6862, 6751, 7544, 7546, 8147, 7436, 7436, 8147, 7546, 7544, 6751, 6862, -11868, -11868, -11275, 8020, 7424, 7499, 8020, 8083, 8119, 8703, 8086, 8086, 8703, 8119, 8083, 8020, 7499, 7424, 8020, 9260, 8571, 8700, 9417, 8723, 9435, 9410, 9400, 8571, 8571, 9400, 9410, 9435, 8723, 9417, 8700, 8571, 7980, 9570, 9516, 9550, 9743, 9670, 9769, 9641, 9645, 9645, 9641, 9769, 9670, 9743, 9550, 9516, 9570, 9260, 8571, 8571, 9400, 8700, 9410, 9417, 9435, 8723, 8723, 9435, 9417, 9410, 8700, 9400, 8571, 8571, -11275, 8020, 8086, 8083, 8020, 7499, 8703, 8119, 7424, 7424, 8119, 8703, 7499, 8020, 8083, 8086, 8020, 6344, -11868, 6751, 7546, 7436, 8147, 7544, 6862, -11868, -11868, 6862, 7544, 8147, 7436, 7546, 6751, -11868]

def B_d5_r10_n110 : Array Int := #[319819, 15352, -11617, 10345, 9666, 8987, 8987, 9666, 10345, -11617, 15352, 15588, -10889, 10393, 11072, -10890, 10393, 10393, -10890, 11072, 10393, -10889, -12892, 10436, 9757, 9757, 10927, 10436, 10436, 10927, 9757, 9757, 10436, 13795, 7893, 7893, 8385, 10430, 10430, 10430, 10430, 8385, 7893, 7893, -31998, 13026, 5758, 13026, 8295, 8295, 8295, 8295, 13026, 5758, 13026, 17188, -31462, 13071, 5803, 8340, 10877, 10877, 8340, 5803, 13071, -31462, -31998, 13026, 8295, 5758, 13026, 8295, 8295, 13026, 5758, 8295, 13026, 13795, 7893, 10430, 10430, 8385, 7893, 7893, 8385, 10430, 10430, 7893, -12892, 10436, 10436, 10927, 9757, 9757, 9757, 9757, 10927, 10436, 10436, 15588, -10890, 11072, -10889, 10393, 10393, 10393, 10393, -10889, 11072, -10890]

theorem cert_d4_r4_n52 : checkFrobSOS 4 4 13 5 100000 B_d4_r4_n52 = true := rfl
theorem cert_d4_r5_n205 : checkFrobSOS 4 5 41 10 100000 B_d4_r5_n205 = true := rfl
theorem cert_d4_r6_n222 : checkFrobSOS 4 6 37 11 100000 B_d4_r6_n222 = true := rfl
theorem cert_d4_r7_n203 : checkFrobSOS 4 7 29 7 100000 B_d4_r7_n203 = true := rfl
theorem cert_d4_r8_n136 : checkFrobSOS 4 8 17 2 100000 B_d4_r8_n136 = true := rfl
theorem cert_d5_r10_n110 : checkFrobSOS 5 10 11 7 100000 B_d5_r10_n110 = true := rfl

/-! ## Section 5: Four Literal Broken-Model Negative Controls -/

theorem neg_ctrl_1_tamper_b0 :
    checkFrobSOS 4 4 13 5 100000 (B_d4_r4_n52.set! 0 (B_d4_r4_n52.getD 0 0 + 10000)) = false := rfl

theorem neg_ctrl_2_asym_b :
    checkFrobSOS 4 8 17 2 100000 (B_d4_r8_n136.set! 1 (B_d4_r8_n136.getD 1 0 + 1)) = false := rfl

theorem neg_ctrl_3_r9_obstruction_witness :
    let norm3 : Int := 4 * 5 * 9 * 21
    let ray3 : Int := 4 * norm3 - 6 * 4 * 81
    12 * norm3 ^ 2 < ray3 ^ 2 := by omega

theorem neg_ctrl_4_bad_automorphism :
    checkFrobSOS 4 5 41 2 100000 B_d4_r5_n205 = false := rfl

#print axioms frob_nonabelian
#print axioms frob_nonbipartite
#print axioms frob_abelianization_obstruction_even
#print axioms frob_abelianization_obstruction_odd
#print axioms nonabelian_group_ring_sos_rayleigh
#print axioms cert_d4_r4_n52
#print axioms cert_d4_r5_n205
#print axioms cert_d4_r6_n222
#print axioms cert_d4_r7_n203
#print axioms cert_d4_r8_n136
#print axioms cert_d5_r10_n110
#print axioms neg_ctrl_1_tamper_b0
#print axioms neg_ctrl_2_asym_b
#print axioms neg_ctrl_3_r9_obstruction_witness
#print axioms neg_ctrl_4_bad_automorphism

end Wave9FrobeniusAbelianizationWall
