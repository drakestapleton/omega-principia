/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/OmegaMatchLobLaw.lean
Standalone Zero-Mathlib Lean 4 formal verification for Paper #504:
Zero-Allocation Pure-Omega Limit Order Book and Clearing Engine (omega-match)
with Wire-Speed Per-Order SHA-256 Anti-Front-Running Proofs, Exact Algebraic
Delta Margin, and 3-of-4 BFT Deterministic Replay.

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaMatchLob

/-! ## Section 1: Integer Clearing, Quantity Conservation & Exact Algebraic Delta Margin -/

structure Account where
  cash    : Int
  resCash : Int
  pos     : Int
  resSell : Int
  deltaM  : Int
deriving Repr, DecidableEq

abbrev Ledger (n : Nat) := Fin n → Account

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0,     _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFin (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def updateFin {n : Nat} {α : Type} (f : Fin n → α) (idx : Fin n) (v : α) : Fin n → α :=
  fun i => if i = idx then v else f i

theorem sumFin_add_point {n : Nat} (f : Fin n → Int) (k : Fin n) (d : Int) :
    sumFin (fun i => if i = k then f i + d else f i) = sumFin f + d := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k = ⟨m, Nat.lt_succ_self m⟩
    · subst hk
      have hne : ∀ (i : Fin m), (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠
          ⟨m, Nat.lt_succ_self m⟩ := by
        intro i h
        have hv : i.val = m := congrArg Fin.val h
        omega
      have hrest : (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + d
          else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        funext i
        simp [hne i]
      simp only [↓reduceIte, hrest]
      omega
    · have hlt : k.val < m := by
        have hklt := k.isLt
        have hne : k.val ≠ m := fun heq => hk (Fin.ext heq)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have htop : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun h => hk h.symm
      have hrest : (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k
          then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + d
          else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          (fun i : Fin m =>
            if i = k' then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + d
            else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        funext i
        have hiff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k) ↔ (i = k') := by
          constructor
          · intro h
            exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
          · intro h
            exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
        simp only [hiff]
      simp only [htop, ↓reduceIte, hrest]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k']
      omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

theorem sumFin_mul_const {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact (Int.add_mul _ _ _).symm

def totalCash {n : Nat} (L : Ledger n) : Int := sumFin (fun i => (L i).cash)
def totalPos {n : Nat} (L : Ledger n) : Int := sumFin (fun i => (L i).pos)
def totalDeltaM {n : Nat} (L : Ledger n) : Int := sumFin (fun i => (L i).deltaM)
def traderEquity (a : Account) (pMark : Int) : Int := a.cash + a.pos * pMark
def traderPnL (a : Account) (pMark : Int) : Int := a.pos * pMark - a.deltaM
def totalEquity {n : Nat} (L : Ledger n) (pMark : Int) : Int :=
  sumFin (fun i => traderEquity (L i) pMark)

def matchFillQty (takerQty restingQty : Nat) : Nat := min takerQty restingQty

/-- Zero phantom fill: matched quantity never exceeds either taker or resting quantity. -/
theorem fill_qty_zero_phantom (takerQty restingQty : Nat) :
    matchFillQty takerQty restingQty ≤ takerQty ∧
    matchFillQty takerQty restingQty ≤ restingQty := by
  unfold matchFillQty
  omega

/-- Exact integer quantity conservation across every partial or full fill. -/
theorem fill_conserves_integer_qty (takerQty restingQty : Nat) :
    let q := matchFillQty takerQty restingQty
    (takerQty - q) + (restingQty - q) + 2 * q = takerQty + restingQty := by
  unfold matchFillQty
  omega

/-- At least one side of every fill is completely exhausted (zero leftover on min side). -/
theorem fill_exhausts_smaller_side (takerQty restingQty : Nat) :
    let q := matchFillQty takerQty restingQty
    takerQty - q = 0 ∨ restingQty - q = 0 := by
  unfold matchFillQty
  omega

def applyBuyerLeg {n : Nat} (L : Ledger n) (b : Fin n) (price q : Int)
    (buyerPassive : Bool) : Ledger n :=
  let notional := price * q
  let old := L b
  updateFin L b {
    cash    := old.cash - notional
    resCash := if buyerPassive then old.resCash - notional else old.resCash
    pos     := old.pos + q
    resSell := old.resSell
    deltaM  := old.deltaM + notional
  }

def applySellerLeg {n : Nat} (L : Ledger n) (s : Fin n) (price q : Int)
    (sellerPassive : Bool) : Ledger n :=
  let notional := price * q
  let old := L s
  updateFin L s {
    cash    := old.cash + notional
    resCash := old.resCash
    pos     := old.pos - q
    resSell := if sellerPassive then old.resSell - q else old.resSell
    deltaM  := old.deltaM - notional
  }

def execTrade {n : Nat} (L : Ledger n) (b s : Fin n) (price q : Int)
    (buyerPassive sellerPassive : Bool) : Ledger n :=
  applySellerLeg (applyBuyerLeg L b price q buyerPassive) s price q sellerPassive

theorem applyBuyerLeg_totalCash {n : Nat} (L : Ledger n) (b : Fin n) (price q : Int)
    (bp : Bool) :
    totalCash (applyBuyerLeg L b price q bp) = totalCash L - price * q := by
  unfold totalCash applyBuyerLeg updateFin
  have h : (fun i => (if i = b then
      { cash := (L b).cash - price * q,
        resCash := if bp then (L b).resCash - price * q else (L b).resCash,
        pos := (L b).pos + q, resSell := (L b).resSell,
        deltaM := (L b).deltaM + price * q : Account } else L i).cash) =
      (fun i => if i = b then (L i).cash + (-(price * q)) else (L i).cash) := by
    funext i; by_cases hi : i = b <;> simp [hi]; omega
  rw [h, sumFin_add_point]
  omega

theorem applySellerLeg_totalCash {n : Nat} (L : Ledger n) (s : Fin n) (price q : Int)
    (sp : Bool) :
    totalCash (applySellerLeg L s price q sp) = totalCash L + price * q := by
  unfold totalCash applySellerLeg updateFin
  have h : (fun i => (if i = s then
      { cash := (L s).cash + price * q, resCash := (L s).resCash,
        pos := (L s).pos - q,
        resSell := if sp then (L s).resSell - q else (L s).resSell,
        deltaM := (L s).deltaM - price * q : Account } else L i).cash) =
      (fun i => if i = s then (L i).cash + price * q else (L i).cash) := by
    funext i; by_cases hi : i = s <;> simp [hi]
  rw [h, sumFin_add_point]

theorem trade_conserves_cash {n : Nat} (L : Ledger n) (b s : Fin n) (price q : Int)
    (bp sp : Bool) :
    totalCash (execTrade L b s price q bp sp) = totalCash L := by
  unfold execTrade
  rw [applySellerLeg_totalCash, applyBuyerLeg_totalCash]
  omega

theorem applyBuyerLeg_totalPos {n : Nat} (L : Ledger n) (b : Fin n) (price q : Int)
    (bp : Bool) :
    totalPos (applyBuyerLeg L b price q bp) = totalPos L + q := by
  unfold totalPos applyBuyerLeg updateFin
  have h : (fun i => (if i = b then
      { cash := (L b).cash - price * q,
        resCash := if bp then (L b).resCash - price * q else (L b).resCash,
        pos := (L b).pos + q, resSell := (L b).resSell,
        deltaM := (L b).deltaM + price * q : Account } else L i).pos) =
      (fun i => if i = b then (L i).pos + q else (L i).pos) := by
    funext i; by_cases hi : i = b <;> simp [hi]
  rw [h, sumFin_add_point]

theorem applySellerLeg_totalPos {n : Nat} (L : Ledger n) (s : Fin n) (price q : Int)
    (sp : Bool) :
    totalPos (applySellerLeg L s price q sp) = totalPos L - q := by
  unfold totalPos applySellerLeg updateFin
  have h : (fun i => (if i = s then
      { cash := (L s).cash + price * q, resCash := (L s).resCash,
        pos := (L s).pos - q,
        resSell := if sp then (L s).resSell - q else (L s).resSell,
        deltaM := (L s).deltaM - price * q : Account } else L i).pos) =
      (fun i => if i = s then (L i).pos + (-q) else (L i).pos) := by
    funext i; by_cases hi : i = s <;> simp [hi]; omega
  rw [h, sumFin_add_point]
  omega

theorem trade_conserves_pos {n : Nat} (L : Ledger n) (b s : Fin n) (price q : Int)
    (bp sp : Bool) :
    totalPos (execTrade L b s price q bp sp) = totalPos L := by
  unfold execTrade
  rw [applySellerLeg_totalPos, applyBuyerLeg_totalPos]
  omega

theorem applyBuyerLeg_totalDeltaM {n : Nat} (L : Ledger n) (b : Fin n) (price q : Int)
    (bp : Bool) :
    totalDeltaM (applyBuyerLeg L b price q bp) = totalDeltaM L + price * q := by
  unfold totalDeltaM applyBuyerLeg updateFin
  have h : (fun i => (if i = b then
      { cash := (L b).cash - price * q,
        resCash := if bp then (L b).resCash - price * q else (L b).resCash,
        pos := (L b).pos + q, resSell := (L b).resSell,
        deltaM := (L b).deltaM + price * q : Account } else L i).deltaM) =
      (fun i => if i = b then (L i).deltaM + price * q else (L i).deltaM) := by
    funext i; by_cases hi : i = b <;> simp [hi]
  rw [h, sumFin_add_point]

theorem applySellerLeg_totalDeltaM {n : Nat} (L : Ledger n) (s : Fin n) (price q : Int)
    (sp : Bool) :
    totalDeltaM (applySellerLeg L s price q sp) = totalDeltaM L - price * q := by
  unfold totalDeltaM applySellerLeg updateFin
  have h : (fun i => (if i = s then
      { cash := (L s).cash + price * q, resCash := (L s).resCash,
        pos := (L s).pos - q,
        resSell := if sp then (L s).resSell - q else (L s).resSell,
        deltaM := (L s).deltaM - price * q : Account } else L i).deltaM) =
      (fun i => if i = s then (L i).deltaM + (-(price * q)) else (L i).deltaM) := by
    funext i; by_cases hi : i = s <;> simp [hi]; omega
  rw [h, sumFin_add_point]
  omega

theorem trade_conserves_deltaM {n : Nat} (L : Ledger n) (b s : Fin n) (price q : Int)
    (bp sp : Bool) :
    totalDeltaM (execTrade L b s price q bp sp) = totalDeltaM L := by
  unfold execTrade
  rw [applySellerLeg_totalDeltaM, applyBuyerLeg_totalDeltaM]
  omega

theorem trade_preserves_book_identity {n : Nat} (L : Ledger n) (initCash : Fin n → Int)
    (hInv : ∀ t, (L t).cash + (L t).deltaM = initCash t)
    (b s : Fin n) (price q : Int) (bp sp : Bool) :
    ∀ t, (execTrade L b s price q bp sp t).cash +
         (execTrade L b s price q bp sp t).deltaM = initCash t := by
  intro t
  unfold execTrade applySellerLeg applyBuyerLeg updateFin
  by_cases hts : t = s
  · subst hts
    by_cases hsb : t = b
    · subst hsb; simp; have := hInv t; omega
    · simp [hsb]; have := hInv t; omega
  · by_cases htb : t = b
    · subst htb; simp [hts]; have := hInv t; omega
    · simp [hts, htb]; exact hInv t

theorem equity_equals_init_plus_pnl (a : Account) (initCash pMark : Int)
    (hId : a.cash + a.deltaM = initCash) :
    traderEquity a pMark = initCash + traderPnL a pMark := by
  unfold traderEquity traderPnL
  omega

theorem total_equity_equals_cash {n : Nat} (L : Ledger n) (hPos : totalPos L = 0) (pMark : Int) :
    totalEquity L pMark = totalCash L := by
  unfold totalEquity traderEquity totalCash
  rw [sumFin_add, sumFin_mul_const]
  change totalCash L + totalPos L * pMark = totalCash L
  rw [hPos]
  simp

theorem trade_conserves_total_equity {n : Nat} (L : Ledger n) (hPos : totalPos L = 0)
    (b s : Fin n) (price q pMark : Int) (bp sp : Bool) :
    totalEquity (execTrade L b s price q bp sp) pMark = totalEquity L pMark := by
  have hPos' : totalPos (execTrade L b s price q bp sp) = 0 := by
    rw [trade_conserves_pos]; exact hPos
  rw [total_equity_equals_cash _ hPos', total_equity_equals_cash _ hPos, trade_conserves_cash]

/-! ## Section 2: Non-Negative Cash & Reservation Solvency -/

def nonNegLedger {n : Nat} (L : Ledger n) : Prop :=
  ∀ t : Fin n, 0 ≤ (L t).resCash ∧ (L t).resCash ≤ (L t).cash

theorem aggressive_buy_fill_preserves_nonneg {n : Nat} (L : Ledger n)
    (hNN : nonNegLedger L) (b s : Fin n) (limitPrice execPrice q : Int)
    (hPricePos : 0 ≤ execPrice) (hPriceImp : execPrice ≤ limitPrice) (hQtyPos : 0 ≤ q)
    (hAdmit : (L b).resCash + limitPrice * q ≤ (L b).cash) :
    nonNegLedger (execTrade L b s execPrice q false true) := by
  have hNotNonNeg : 0 ≤ execPrice * q := Int.mul_nonneg hPricePos hQtyPos
  have hNotLe : execPrice * q ≤ limitPrice * q := Int.mul_le_mul_of_nonneg_right hPriceImp hQtyPos
  intro t
  unfold execTrade applySellerLeg applyBuyerLeg updateFin
  by_cases hts : t = s
  · subst hts
    by_cases htb : t = b
    · subst htb; simp; have ⟨h1, h2⟩ := hNN t; omega
    · simp [htb]; have ⟨h1, h2⟩ := hNN t; omega
  · by_cases htb : t = b
    · subst htb; simp [hts]; have ⟨h1, _⟩ := hNN t; omega
    · simp [hts, htb]; exact hNN t

theorem passive_buy_fill_preserves_nonneg {n : Nat} (L : Ledger n)
    (hNN : nonNegLedger L) (b s : Fin n) (execPrice q : Int)
    (hPricePos : 0 ≤ execPrice) (hQtyPos : 0 ≤ q)
    (hRes : execPrice * q ≤ (L b).resCash) :
    nonNegLedger (execTrade L b s execPrice q true false) := by
  have hNotNonNeg : 0 ≤ execPrice * q := Int.mul_nonneg hPricePos hQtyPos
  intro t
  unfold execTrade applySellerLeg applyBuyerLeg updateFin
  by_cases hts : t = s
  · subst hts
    by_cases htb : t = b
    · subst htb; simp; have ⟨h1, h2⟩ := hNN t; omega
    · simp [htb]; have ⟨h1, h2⟩ := hNN t; omega
  · by_cases htb : t = b
    · subst htb; simp [hts]; have ⟨_, h2⟩ := hNN t; omega
    · simp [hts, htb]; exact hNN t

def reserveBuy {n : Nat} (L : Ledger n) (b : Fin n) (limitPrice remQ : Int) : Ledger n :=
  let old := L b
  updateFin L b { old with resCash := old.resCash + limitPrice * remQ }

theorem buy_rest_preserves_nonneg {n : Nat} (L : Ledger n) (hNN : nonNegLedger L)
    (b : Fin n) (limitPrice remQ : Int)
    (hPricePos : 0 ≤ limitPrice) (hQtyPos : 0 ≤ remQ)
    (hAdmit : (L b).resCash + limitPrice * remQ ≤ (L b).cash) :
    nonNegLedger (reserveBuy L b limitPrice remQ) := by
  have hNotNonNeg : 0 ≤ limitPrice * remQ := Int.mul_nonneg hPricePos hQtyPos
  intro t
  unfold reserveBuy updateFin
  by_cases htb : t = b
  · subst htb; simp; have ⟨h1, _⟩ := hNN t; omega
  · simp [htb]; exact hNN t

def releaseBuy {n : Nat} (L : Ledger n) (b : Fin n) (limitPrice remQ : Int) : Ledger n :=
  let old := L b
  updateFin L b { old with resCash := old.resCash - limitPrice * remQ }

theorem cancel_buy_preserves_nonneg {n : Nat} (L : Ledger n) (hNN : nonNegLedger L)
    (b : Fin n) (limitPrice remQ : Int)
    (hPricePos : 0 ≤ limitPrice) (hQtyPos : 0 ≤ remQ)
    (hRes : limitPrice * remQ ≤ (L b).resCash) :
    nonNegLedger (releaseBuy L b limitPrice remQ) ∧
    totalCash (releaseBuy L b limitPrice remQ) = totalCash L := by
  have hNotNonNeg : 0 ≤ limitPrice * remQ := Int.mul_nonneg hPricePos hQtyPos
  constructor
  · intro t
    unfold releaseBuy updateFin
    by_cases htb : t = b
    · subst htb; simp; have ⟨_, h2⟩ := hNN t; omega
    · simp [htb]; exact hNN t
  · unfold totalCash releaseBuy updateFin
    have h : (fun i => (if i = b then
        { L b with resCash := (L b).resCash - limitPrice * remQ } else L i).cash) =
        (fun i => (L i).cash) := by
      funext i; by_cases hi : i = b <;> simp [hi]
    rw [h]

/-! ## Section 3: Price-Time Priority, Non-Crossing Spread & 2-Level Bitmask Tick Indexing -/

structure RestingOrder where
  price : Nat
  seq   : Nat
  qty   : Nat
deriving Repr, DecidableEq

def bidPrecedes (o1 o2 : RestingOrder) : Prop :=
  o2.price < o1.price ∨ (o1.price = o2.price ∧ o1.seq < o2.seq)

def askPrecedes (o1 o2 : RestingOrder) : Prop :=
  o1.price < o2.price ∨ (o1.price = o2.price ∧ o1.seq < o2.seq)

def OrderedBy (R : RestingOrder → RestingOrder → Prop) : List RestingOrder → Prop
  | []           => True
  | [_]          => True
  | x :: y :: xs => R x y ∧ OrderedBy R (y :: xs)

def NonCrossing (bids asks : List RestingOrder) : Prop :=
  ∀ b ∈ bids, ∀ a ∈ asks, b.price < a.price

theorem bidPrecedes_trans {x y z : RestingOrder}
    (h1 : bidPrecedes x y) (h2 : bidPrecedes y z) : bidPrecedes x z := by
  unfold bidPrecedes at *; omega

theorem bidPrecedes_irrefl (x : RestingOrder) : ¬ bidPrecedes x x := by
  unfold bidPrecedes; omega

theorem askPrecedes_trans {x y z : RestingOrder}
    (h1 : askPrecedes x y) (h2 : askPrecedes y z) : askPrecedes x z := by
  unfold askPrecedes at *; omega

theorem askPrecedes_irrefl (x : RestingOrder) : ¬ askPrecedes x x := by
  unfold askPrecedes; omega

theorem bid_head_best : ∀ (x : RestingOrder) (xs : List RestingOrder),
    OrderedBy bidPrecedes (x :: xs) → ∀ y ∈ xs, bidPrecedes x y := by
  intro x xs
  induction xs generalizing x with
  | nil => intro _ y hy; cases hy
  | cons z zs ih =>
    intro hOrd y hy
    have ⟨hxz, hRest⟩ := hOrd
    cases hy with
    | head => exact hxz
    | tail _ hMem => exact bidPrecedes_trans hxz (ih z hRest y hMem)

theorem ask_head_best : ∀ (x : RestingOrder) (xs : List RestingOrder),
    OrderedBy askPrecedes (x :: xs) → ∀ y ∈ xs, askPrecedes x y := by
  intro x xs
  induction xs generalizing x with
  | nil => intro _ y hy; cases hy
  | cons z zs ih =>
    intro hOrd y hy
    have ⟨hxz, hRest⟩ := hOrd
    cases hy with
    | head => exact hxz
    | tail _ hMem => exact askPrecedes_trans hxz (ih z hRest y hMem)

def insertBy (cmp : RestingOrder → RestingOrder → Bool) (o : RestingOrder) :
    List RestingOrder → List RestingOrder
  | []      => [o]
  | x :: xs => if cmp o x then o :: x :: xs else x :: insertBy cmp o xs

def bidBeforeBool (o1 o2 : RestingOrder) : Bool :=
  decide (o2.price < o1.price ∨ (o1.price = o2.price ∧ o1.seq < o2.seq))

def askBeforeBool (o1 o2 : RestingOrder) : Bool :=
  decide (o1.price < o2.price ∨ (o1.price = o2.price ∧ o1.seq < o2.seq))

theorem insert_bid_preserves_priority (o : RestingOrder) (bids : List RestingOrder)
    (hOrd : OrderedBy bidPrecedes bids)
    (hFresh : ∀ x ∈ bids, x.seq < o.seq) :
    OrderedBy bidPrecedes (insertBy bidBeforeBool o bids) := by
  induction bids with
  | nil => trivial
  | cons x xs ih =>
    unfold insertBy
    by_cases hcmp : bidBeforeBool o x = true
    · simp only [hcmp, ↓reduceIte]
      have hox : bidPrecedes o x := by
        unfold bidBeforeBool at hcmp; unfold bidPrecedes; exact of_decide_eq_true hcmp
      exact ⟨hox, hOrd⟩
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (x.price < o.price ∨ (o.price = x.price ∧ o.seq < x.seq)) := by
        unfold bidBeforeBool at hcmp
        intro hc
        exact hcmp (decide_eq_true hc)
      have hxseq : x.seq < o.seq := hFresh x (List.Mem.head _)
      have hxo : bidPrecedes x o := by unfold bidPrecedes; omega
      cases xs with
      | nil => exact ⟨hxo, trivial⟩
      | cons y ys =>
        have ⟨hxy, hyOrd⟩ := hOrd
        have hFresh' : ∀ z ∈ (y :: ys), z.seq < o.seq :=
          fun z hz => hFresh z (List.Mem.tail _ hz)
        have hTail := ih hyOrd hFresh'
        unfold insertBy at hTail ⊢
        by_cases hcy : bidBeforeBool o y = true
        · simp only [hcy, ↓reduceIte] at hTail ⊢
          exact ⟨hxo, hTail⟩
        · simp only [hcy, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
          exact ⟨hxy, hTail⟩

theorem insert_ask_preserves_priority (o : RestingOrder) (asks : List RestingOrder)
    (hOrd : OrderedBy askPrecedes asks)
    (hFresh : ∀ x ∈ asks, x.seq < o.seq) :
    OrderedBy askPrecedes (insertBy askBeforeBool o asks) := by
  induction asks with
  | nil => trivial
  | cons x xs ih =>
    unfold insertBy
    by_cases hcmp : askBeforeBool o x = true
    · simp only [hcmp, ↓reduceIte]
      have hox : askPrecedes o x := by
        unfold askBeforeBool at hcmp; unfold askPrecedes; exact of_decide_eq_true hcmp
      exact ⟨hox, hOrd⟩
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (o.price < x.price ∨ (o.price = x.price ∧ o.seq < x.seq)) := by
        unfold askBeforeBool at hcmp
        intro hc
        exact hcmp (decide_eq_true hc)
      have hxseq : x.seq < o.seq := hFresh x (List.Mem.head _)
      have hxo : askPrecedes x o := by unfold askPrecedes; omega
      cases xs with
      | nil => exact ⟨hxo, trivial⟩
      | cons y ys =>
        have ⟨hxy, hyOrd⟩ := hOrd
        have hFresh' : ∀ z ∈ (y :: ys), z.seq < o.seq :=
          fun z hz => hFresh z (List.Mem.tail _ hz)
        have hTail := ih hyOrd hFresh'
        unfold insertBy at hTail ⊢
        by_cases hcy : askBeforeBool o y = true
        · simp only [hcy, ↓reduceIte] at hTail ⊢
          exact ⟨hxo, hTail⟩
        · simp only [hcy, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
          exact ⟨hxy, hTail⟩

theorem rest_bid_preserves_noncrossing (o : RestingOrder) (bids asks : List RestingOrder)
    (hNC : NonCrossing bids asks)
    (hExhausted : ∀ a ∈ asks, o.price < a.price) :
    NonCrossing (insertBy bidBeforeBool o bids) asks := by
  intro b hb a ha
  induction bids with
  | nil =>
    simp only [insertBy, List.mem_singleton] at hb
    subst hb
    exact hExhausted a ha
  | cons x xs ih =>
    unfold insertBy at hb
    by_cases hcmp : bidBeforeBool o x = true
    · simp only [hcmp, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | rfl | hmem
      · exact hExhausted a ha
      · exact hNC b (List.Mem.head _) a ha
      · exact hNC b (List.Mem.tail _ hmem) a ha
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact hNC b (List.Mem.head _) a ha
      · exact ih (fun z hz w hw => hNC z (List.Mem.tail _ hz) w hw) hmem

theorem rest_ask_preserves_noncrossing (o : RestingOrder) (bids asks : List RestingOrder)
    (hNC : NonCrossing bids asks)
    (hExhausted : ∀ b ∈ bids, b.price < o.price) :
    NonCrossing bids (insertBy askBeforeBool o asks) := by
  intro b hb a ha
  induction asks with
  | nil =>
    simp only [insertBy, List.mem_singleton] at ha
    subst ha
    exact hExhausted b hb
  | cons x xs ih =>
    unfold insertBy at ha
    by_cases hcmp : askBeforeBool o x = true
    · simp only [hcmp, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | rfl | hmem
      · exact hExhausted b hb
      · exact hNC b hb a (List.Mem.head _)
      · exact hNC b hb a (List.Mem.tail _ hmem)
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact hNC b hb a (List.Mem.head _)
      · exact ih (fun z hz w hw => hNC z hz w (List.Mem.tail _ hw)) hmem

theorem heads_noncrossing_implies_all (b0 a0 : RestingOrder) (bs as_ : List RestingOrder)
    (hOrdB : OrderedBy bidPrecedes (b0 :: bs))
    (hOrdA : OrderedBy askPrecedes (a0 :: as_))
    (hSpread : b0.price < a0.price) :
    NonCrossing (b0 :: bs) (a0 :: as_) := by
  intro b hb a ha
  have hbLe : b.price ≤ b0.price := by
    cases hb with
    | head => exact Nat.le_refl _
    | tail _ hmem =>
      have h := bid_head_best b0 bs hOrdB b hmem
      unfold bidPrecedes at h; omega
  have haGe : a0.price ≤ a.price := by
    cases ha with
    | head => exact Nat.le_refl _
    | tail _ hmem =>
      have h := ask_head_best a0 as_ hOrdA a hmem
      unfold askPrecedes at h; omega
  omega

/-- 2-level 64-bit occupancy bitmask maps `(blk, bit) ∈ [0..63] × [0..63]` bijectively to 4,096 ticks. -/
def tickIndex (blk bit : Nat) : Nat := blk * 64 + bit

theorem tickIndex_in_4096_bounds (blk bit : Nat) (hBlk : blk < 64) (hBit : bit < 64) :
    tickIndex blk bit < 4096 := by
  unfold tickIndex; omega

theorem tickIndex_injective (blk1 bit1 blk2 bit2 : Nat)
    (hBit1 : bit1 < 64) (hBit2 : bit2 < 64)
    (hEq : tickIndex blk1 bit1 = tickIndex blk2 bit2) :
    blk1 = blk2 ∧ bit1 = bit2 := by
  unfold tickIndex at hEq; omega

/-! ## Section 4: Per-Order SHA-256 Chain Tamper Detection & 3-of-4 BFT Quorum Safety -/

structure OrderEvent where
  seq   : Nat
  meta_ : Nat
  oid   : Nat
  px    : Nat
  lots  : Nat
deriving Repr, DecidableEq

/-- Canonical chained digest: `H_n = compress(H_{n-1}, e_n)` mirroring `msha_step`. -/
def chainDigest {H : Type} (compress : H → OrderEvent → H) (init : H) : List OrderEvent → H
  | []      => init
  | e :: es => chainDigest compress (compress init e) es

/-- Collision-resistance hypothesis for a single 52-byte SHA-256 compression block. -/
def CompressInjective {H : Type} (compress : H → OrderEvent → H) : Prop :=
  ∀ h1 h2 e1 e2, compress h1 e1 = compress h2 e2 → h1 = h2 ∧ e1 = e2

theorem chainDigest_deterministic {H : Type} (compress : H → OrderEvent → H)
    (init : H) (ev1 ev2 : List OrderEvent) (hEq : ev1 = ev2) :
    chainDigest compress init ev1 = chainDigest compress init ev2 := by
  rw [hEq]

theorem chainDigest_same_len_injective {H : Type} (compress : H → OrderEvent → H)
    (hInj : CompressInjective compress) :
    ∀ (ev1 ev2 : List OrderEvent) (h1 h2 : H),
      ev1.length = ev2.length →
      chainDigest compress h1 ev1 = chainDigest compress h2 ev2 →
      h1 = h2 ∧ ev1 = ev2 := by
  intro ev1
  induction ev1 with
  | nil =>
    intro ev2 h1 h2 hLen hDig
    cases ev2 with
    | nil => exact ⟨hDig, rfl⟩
    | cons _ _ => simp at hLen
  | cons a as ih =>
    intro ev2 h1 h2 hLen hDig
    cases ev2 with
    | nil => simp at hLen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [chainDigest] at hDig
      have ⟨hStep, hTail⟩ := ih bs (compress h1 a) (compress h2 b) hLen hDig
      have ⟨hPrev, hHead⟩ := hInj h1 h2 a b hStep
      subst hPrev; subst hHead; subst hTail
      exact ⟨rfl, rfl⟩

/-- Any payload modification on an equal-length order stream alters the final SHA-256 chain root. -/
theorem chain_tamper_detected {H : Type} (compress : H → OrderEvent → H)
    (hInj : CompressInjective compress) (init : H)
    (ev1 ev2 : List OrderEvent) (hLen : ev1.length = ev2.length) (hNe : ev1 ≠ ev2) :
    chainDigest compress init ev1 ≠ chainDigest compress init ev2 := by
  intro hEq
  have ⟨_, hSame⟩ := chainDigest_same_len_injective compress hInj ev1 ev2 init init hLen hEq
  exact hNe hSame

/-- Front-running adjacent order reorder `(a, b) -> (b, a)` with `a ≠ b` alters the SHA-256 chain root. -/
theorem chain_frontrun_swap_detected {H : Type} (compress : H → OrderEvent → H)
    (hInj : CompressInjective compress) (init : H)
    (pre suf : List OrderEvent) (a b : OrderEvent) (hNe : a ≠ b) :
    chainDigest compress init (pre ++ a :: b :: suf) ≠
    chainDigest compress init (pre ++ b :: a :: suf) := by
  apply chain_tamper_detected compress hInj init
  · simp
  · intro hEq
    have hTail := List.append_cancel_left hEq
    have hAB : a = b := (List.cons.inj hTail).1
    exact hNe hAB

/-- 3-of-4 BFT quorum count over 4 replicas. -/
def countAgree (d : Nat) (r0 r1 r2 r3 : Nat) : Nat :=
  (if r0 = d then 1 else 0) + (if r1 = d then 1 else 0) +
  (if r2 = d then 1 else 0) + (if r3 = d then 1 else 0)

def hasQuorum3of4 (d : Nat) (r0 r1 r2 r3 : Nat) : Prop :=
  countAgree d r0 r1 r2 r3 ≥ 3

/-- 3-of-4 BFT safety: no two distinct digests can simultaneously reach a 3-of-4 quorum. -/
theorem bft_3of4_quorum_unique (d1 d2 r0 r1 r2 r3 : Nat)
    (hq1 : hasQuorum3of4 d1 r0 r1 r2 r3)
    (hq2 : hasQuorum3of4 d2 r0 r1 r2 r3) :
    d1 = d2 := by
  unfold hasQuorum3of4 countAgree at hq1 hq2
  by_cases hEq : d1 = d2
  · exact hEq
  · have h0 : (if r0 = d1 then 1 else 0) + (if r0 = d2 then 1 else 0) ≤ 1 := by
      by_cases c1 : r0 = d1
      · subst c1; simp [hEq]
      · simp [c1]; split <;> omega
    have h1 : (if r1 = d1 then 1 else 0) + (if r1 = d2 then 1 else 0) ≤ 1 := by
      by_cases c1 : r1 = d1
      · subst c1; simp [hEq]
      · simp [c1]; split <;> omega
    have h2 : (if r2 = d1 then 1 else 0) + (if r2 = d2 then 1 else 0) ≤ 1 := by
      by_cases c1 : r2 = d1
      · subst c1; simp [hEq]
      · simp [c1]; split <;> omega
    have h3 : (if r3 = d1 then 1 else 0) + (if r3 = d2 then 1 else 0) ≤ 1 := by
      by_cases c1 : r3 = d1
      · subst c1; simp [hEq]
      · simp [c1]; split <;> omega
    omega

/-- Single Byzantine front-running replica is tolerated: 3 honest replicas still commit. -/
theorem bft_3of4_tolerates_one_byzantine (honest byz : Nat) :
    hasQuorum3of4 honest honest honest honest byz := by
  unfold hasQuorum3of4 countAgree
  simp only [↓reduceIte]
  split <;> omega

/-! ## Section 5: Broken-Model Negative Controls (8 Non-Vacuity Refutations) -/

def brokenMintTrade {n : Nat} (L : Ledger n) (b s : Fin n) (price q : Int) : Ledger n :=
  let L1 := applyBuyerLeg L b price q false
  let old := L1 s
  updateFin L1 s { old with cash := old.cash + price * q + 1 }

/-- NC1: Broken clearing step minting +1 tick violates exact cash conservation. -/
theorem neg_ctrl_broken_mint_violates_cash :
    let L : Ledger 2 := fun _ => ⟨1000, 0, 0, 0, 0⟩
    totalCash (brokenMintTrade L ⟨0, by decide⟩ ⟨1, by decide⟩ 100 5) ≠ totalCash L := by
  decide

/-- NC2: Broken phantom fill exceeding resting quantity violates zero-phantom-fill bound. -/
theorem neg_ctrl_phantom_fill_violates_qty_conservation :
    let takerQty := 10
    let restingQty := 6
    let phantomFill := 8
    ¬ (phantomFill ≤ restingQty) ∧ phantomFill ≠ matchFillQty takerQty restingQty := by
  decide

/-- NC3: Unreserved buy order exceeding available cash drives balance negative (-50). -/
theorem neg_ctrl_unreserved_buy_violates_nonneg :
    ¬ nonNegLedger (execTrade (fun _ : Fin 2 => ⟨100, 0, 0, 0, 0⟩)
        ⟨0, by decide⟩ ⟨1, by decide⟩ 50 3 false true) := by
  intro h
  have h0 := (h ⟨0, by decide⟩).2
  have hlt : (execTrade (fun _ : Fin 2 => ⟨100, 0, 0, 0, 0⟩)
      ⟨0, by decide⟩ ⟨1, by decide⟩ 50 3 false true ⟨0, by decide⟩).cash = -50 := by decide
  have hres : (execTrade (fun _ : Fin 2 => ⟨100, 0, 0, 0, 0⟩)
      ⟨0, by decide⟩ ⟨1, by decide⟩ 50 3 false true ⟨0, by decide⟩).resCash = 0 := by decide
  rw [hlt, hres] at h0
  omega

/-- NC4: Resting bid at 105 against ask at 100 violates the non-crossing spread invariant. -/
theorem neg_ctrl_crossing_book_violates_spread :
    ¬ NonCrossing [⟨105, 1, 10⟩] [⟨100, 2, 10⟩] := by
  intro h
  have hc := h ⟨105, 1, 10⟩ (List.Mem.head _) ⟨100, 2, 10⟩ (List.Mem.head _)
  dsimp only at hc
  omega

/-- NC5: LIFO queue inversion at equal tick (seq 2 ahead of seq 1) violates FIFO price-time priority. -/
theorem neg_ctrl_lifo_inversion_violates_fifo_priority :
    ¬ OrderedBy bidPrecedes [⟨12000, 2, 10⟩, ⟨12000, 1, 10⟩] := by
  intro h
  have h12 := h.1
  unfold bidPrecedes at h12
  dsimp only at h12
  omega

/-- NC6: Front-running adjacent order swap changes chain digest under injective compression. -/
theorem neg_ctrl_frontrun_swap_changes_chain_digest {H : Type}
    (compress : H → OrderEvent → H) (hInj : CompressInjective compress) (init : H) :
    chainDigest compress init [⟨42, 1, 42, 12050, 10⟩, ⟨43, 1, 43, 12055, 5⟩] ≠
    chainDigest compress init [⟨43, 1, 43, 12055, 5⟩, ⟨42, 1, 42, 12050, 10⟩] := by
  have h := chain_frontrun_swap_detected compress hInj init [] []
    ⟨42, 1, 42, 12050, 10⟩ ⟨43, 1, 43, 12055, 5⟩ (by decide)
  simpa using h

/-- NC7: 1-bit payload tamper on order price (12000 -> 12001) alters chain digest. -/
theorem neg_ctrl_one_bit_price_tamper_changes_chain_digest {H : Type}
    (compress : H → OrderEvent → H) (hInj : CompressInjective compress) (init : H) :
    chainDigest compress init [⟨100, 1, 100, 12000, 25⟩] ≠
    chainDigest compress init [⟨100, 1, 100, 12001, 25⟩] := by
  apply chain_tamper_detected compress hInj init
  · rfl
  · decide

/-- NC8: Two distinct Byzantine replicas prevent 3-of-4 quorum (max cluster 2 < 3 -> QUORUM_HALT). -/
theorem neg_ctrl_two_byzantine_replicas_fail_3of4_quorum :
    ∀ d : Nat, ¬ hasQuorum3of4 d 111 111 222 333 := by
  intro d hq
  unfold hasQuorum3of4 countAgree at hq
  by_cases h1 : 111 = d
  · subst h1; simp at hq
  · by_cases h2 : 222 = d
    · subst h2; simp at hq
    · by_cases h3 : 333 = d
      · subst h3; simp at hq
      · simp [h1, h2, h3] at hq

/-! ## Axiom Hygiene Audits (Standard Core Axioms Only) -/

#print axioms fill_qty_zero_phantom
#print axioms fill_conserves_integer_qty
#print axioms fill_exhausts_smaller_side
#print axioms trade_conserves_cash
#print axioms trade_conserves_pos
#print axioms trade_conserves_deltaM
#print axioms trade_preserves_book_identity
#print axioms equity_equals_init_plus_pnl
#print axioms total_equity_equals_cash
#print axioms trade_conserves_total_equity
#print axioms aggressive_buy_fill_preserves_nonneg
#print axioms passive_buy_fill_preserves_nonneg
#print axioms buy_rest_preserves_nonneg
#print axioms cancel_buy_preserves_nonneg
#print axioms insert_bid_preserves_priority
#print axioms insert_ask_preserves_priority
#print axioms rest_bid_preserves_noncrossing
#print axioms rest_ask_preserves_noncrossing
#print axioms heads_noncrossing_implies_all
#print axioms tickIndex_in_4096_bounds
#print axioms tickIndex_injective
#print axioms chain_tamper_detected
#print axioms chain_frontrun_swap_detected
#print axioms bft_3of4_quorum_unique
#print axioms bft_3of4_tolerates_one_byzantine
#print axioms neg_ctrl_broken_mint_violates_cash
#print axioms neg_ctrl_phantom_fill_violates_qty_conservation
#print axioms neg_ctrl_unreserved_buy_violates_nonneg
#print axioms neg_ctrl_crossing_book_violates_spread
#print axioms neg_ctrl_lifo_inversion_violates_fifo_priority
#print axioms neg_ctrl_frontrun_swap_changes_chain_digest
#print axioms neg_ctrl_one_bit_price_tamper_changes_chain_digest
#print axioms neg_ctrl_two_byzantine_replicas_fail_3of4_quorum

end OmegaMatchLob
