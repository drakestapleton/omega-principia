/-
  BatchedFmmGpuSchedule.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the GB10 Batched Fast
  Matrix Multiplication (FMM) persistent GPU schedule, compact signed Z_T
  gather/scatter soundness over non-commutative B x B block rings, BF16/FP32
  exact integer envelope, finite multiplication-count savings, and literal
  broken-model negative controls.

  Requirements enforced:
    * Zero Mathlib / external imports (pure Lean 4.36.0 core).
    * Zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero custom axioms.
    * `#print axioms` on every main theorem and every negative control.
-/

namespace BatchedFmmGpuSchedule

/-! ## 1. Persistent 1D Grid to (r, mt) Tile Bijection -/

/-- Number of M-tiles per rank, `mt_b = 2^mt_shift`. -/
def mtB (mt_shift : Nat) : Nat := 2 ^ mt_shift

/-- Decode linear work-item index `wm` into `(r, mt)` tile coordinates. -/
def decodeTile (mt_shift wm : Nat) : Nat × Nat :=
  (wm / mtB mt_shift, wm % mtB mt_shift)

/-- Encode `(r, mt)` tile coordinates into linear work-item index `wm`. -/
def encodeTile (mt_shift r mt : Nat) : Nat :=
  r * mtB mt_shift + mt

/-- Work-item index visited by CTA `cta` on persistent-loop iteration `step`. -/
def gridWorkItem (gx cta step : Nat) : Nat :=
  cta + step * gx

theorem mtB_pos (mt_shift : Nat) : 0 < mtB mt_shift := by
  unfold mtB
  exact Nat.two_pow_pos mt_shift

theorem decode_lt_bounds (R mt_shift wm : Nat) (hwm : wm < R * mtB mt_shift) :
    (decodeTile mt_shift wm).1 < R ∧ (decodeTile mt_shift wm).2 < mtB mt_shift := by
  have hpos : 0 < mtB mt_shift := mtB_pos mt_shift
  unfold decodeTile
  constructor
  · apply Nat.lt_of_not_le
    intro hge
    have h1 : R * mtB mt_shift ≤ (wm / mtB mt_shift) * mtB mt_shift :=
      Nat.mul_le_mul_right (mtB mt_shift) hge
    have hdm : mtB mt_shift * (wm / mtB mt_shift) + wm % mtB mt_shift = wm :=
      Nat.div_add_mod wm (mtB mt_shift)
    have hcomm : (wm / mtB mt_shift) * mtB mt_shift = mtB mt_shift * (wm / mtB mt_shift) :=
      Nat.mul_comm _ _
    omega
  · exact Nat.mod_lt wm hpos

theorem encode_decode_inv (mt_shift wm : Nat) :
    encodeTile mt_shift (decodeTile mt_shift wm).1 (decodeTile mt_shift wm).2 = wm := by
  unfold encodeTile decodeTile
  rw [Nat.mul_comm]
  exact Nat.div_add_mod wm (mtB mt_shift)

theorem encode_lt_total (R mt_shift r mt : Nat) (hr : r < R) (hmt : mt < mtB mt_shift) :
    encodeTile mt_shift r mt < R * mtB mt_shift := by
  unfold encodeTile
  have h1 : r * mtB mt_shift + mt < r * mtB mt_shift + mtB mt_shift :=
    Nat.add_lt_add_left hmt (r * mtB mt_shift)
  have h2 : r * mtB mt_shift + mtB mt_shift = (r + 1) * mtB mt_shift := by
    rw [Nat.succ_mul]
  have h3 : (r + 1) * mtB mt_shift ≤ R * mtB mt_shift :=
    Nat.mul_le_mul_right (mtB mt_shift) (Nat.succ_le_of_lt hr)
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

theorem decode_encode_inv (mt_shift r mt : Nat) (hmt : mt < mtB mt_shift) :
    decodeTile mt_shift (encodeTile mt_shift r mt) = (r, mt) := by
  have hpos : 0 < mtB mt_shift := mtB_pos mt_shift
  unfold decodeTile encodeTile
  have hdiv : (r * mtB mt_shift + mt) / mtB mt_shift = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right mt r hpos, Nat.div_eq_of_lt hmt, Nat.zero_add]
  have hmod : (r * mtB mt_shift + mt) % mtB mt_shift = mt := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmt]
  exact Prod.ext hdiv hmod

theorem persistent_grid_unique (gx wm : Nat) (hgx : 0 < gx) :
    ∃ cta step, cta < gx ∧ gridWorkItem gx cta step = wm ∧
      ∀ cta' step', cta' < gx → gridWorkItem gx cta' step' = wm →
        cta' = cta ∧ step' = step := by
  refine ⟨wm % gx, wm / gx, Nat.mod_lt wm hgx, ?_, ?_⟩
  · unfold gridWorkItem
    rw [Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod wm gx
  · intro cta' step' hcta' heq
    unfold gridWorkItem at heq
    have hmod : wm % gx = cta' := by
      rw [← heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcta']
    have hdiv : wm / gx = step' := by
      rw [← heq, Nat.add_mul_div_right cta' step' hgx, Nat.div_eq_of_lt hcta', Nat.zero_add]
    exact ⟨hmod.symm, hdiv.symm⟩

/--
  Main Theorem 1: `batched_grid_bijection`.
  A 1D persistent grid with `gx >= 1` CTAs and `total_rmt = R * 2^mt_shift`
  visits every `(r, mt)` tile pair (`0 <= r < R`, `0 <= mt < 2^mt_shift`)
  exactly once via `r = wm / mt_b`, `mt = wm % mt_b` as an exact bijection.
-/
theorem batched_grid_bijection (gx R mt_shift : Nat) (hgx : 0 < gx) :
    let total_rmt := R * mtB mt_shift
    (∀ wm, wm < total_rmt →
      (decodeTile mt_shift wm).1 < R ∧
      (decodeTile mt_shift wm).2 < mtB mt_shift ∧
      encodeTile mt_shift (decodeTile mt_shift wm).1 (decodeTile mt_shift wm).2 = wm) ∧
    (∀ r mt, r < R → mt < mtB mt_shift →
      encodeTile mt_shift r mt < total_rmt ∧
      decodeTile mt_shift (encodeTile mt_shift r mt) = (r, mt) ∧
      ∃ cta step, cta < gx ∧
        gridWorkItem gx cta step = encodeTile mt_shift r mt ∧
        gridWorkItem gx cta step < total_rmt ∧
        ∀ cta' step', cta' < gx →
          gridWorkItem gx cta' step' = encodeTile mt_shift r mt →
          cta' = cta ∧ step' = step) := by
  intro total_rmt
  constructor
  · intro wm hwm
    have hb := decode_lt_bounds R mt_shift wm hwm
    exact ⟨hb.1, hb.2, encode_decode_inv mt_shift wm⟩
  · intro r mt hr hmt
    have hlt := encode_lt_total R mt_shift r mt hr hmt
    have hdec := decode_encode_inv mt_shift r mt hmt
    obtain ⟨cta, step, hcta, heq, huniq⟩ := persistent_grid_unique gx (encodeTile mt_shift r mt) hgx
    refine ⟨hlt, hdec, cta, step, hcta, heq, ?_, huniq⟩
    rw [heq]
    exact hlt

/-! ## 2. Compact Signed Z_T Gather/Scatter Soundness over Non-Commutative B x B Blocks -/

/-- Compact sign encoding `{-1, +1}` stored in VRAM tables `UTBL`, `VTBL`, `WTBL`. -/
inductive Sign where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

/-- Map `Sign` to `Int` (`+1` or `-1`). -/
def Sign.toInt : Sign → Int
  | Sign.pos => 1
  | Sign.neg => -1

/-- A `B x B` integer block matrix (entries outside `B x B` are ignored by `matMul B`). -/
abbrev BlockMat := Nat → Nat → Int

/-- Zero block matrix. -/
def matZero : BlockMat := fun _ _ => 0

/-- Block matrix addition. -/
def matAdd (X Y : BlockMat) : BlockMat := fun i j => X i j + Y i j

/-- Scalar multiplication of a block matrix by an integer. -/
def matScale (c : Int) (X : BlockMat) : BlockMat := fun i j => c * X i j

/-- Finite sum `∑_{t=0}^{n-1} f t` in `Int`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Non-commutative `B x B` block matrix multiplication. -/
def matMul (B : Nat) (X Y : BlockMat) : BlockMat :=
  fun i j => finSum B (fun k => X i k * Y k j)

theorem finSum_congr (n : Nat) (f g : Nat → Int) (h : ∀ t, t < n → f t = g t) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun t => f t + g t) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_single (n idx : Nat) (val : Int) (hidx : idx < n) :
    finSum n (fun t => (if idx = t then val else 0)) = val := by
  induction n with
  | zero => cases hidx
  | succ n ih =>
    simp only [finSum]
    by_cases h : idx = n
    · subst h
      have hprev : finSum idx (fun t => if idx = t then val else 0) = 0 := by
        rw [finSum_congr idx _ (fun _ => 0)]
        · exact finSum_zero idx
        · intro t ht
          have hne : idx ≠ t := Nat.ne_of_gt ht
          simp [hne]
      simp [hprev]
    · have hlt : idx < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) h
      simp [h, ih hlt]

theorem matMul_congr (B : Nat) (X1 X2 Y1 Y2 : BlockMat)
    (hX : ∀ i j, X1 i j = X2 i j) (hY : ∀ i j, Y1 i j = Y2 i j) :
    ∀ i j, matMul B X1 Y1 i j = matMul B X2 Y2 i j := by
  intro i j
  unfold matMul
  apply finSum_congr
  intro k _
  rw [hX i k, hY k j]

/-- Compact VRAM gather/scatter table row: list of `(base_idx, +-1)` entries. -/
abbrev SparseRow := List (Nat × Sign)

/-- Dense `Z_T` coefficient induced by a compact signed `(base, +-1)` row. -/
def denseCoeff : SparseRow → Nat → Int
  | [], _ => 0
  | (base, s) :: rest, idx => (if base = idx then s.toInt else 0) + denseCoeff rest idx

/-- Sparse gather over a compact signed `(base, +-1)` table row. -/
def gatherSparse : SparseRow → (Nat → BlockMat) → BlockMat
  | [], _ => matZero
  | (base, s) :: rest, blocks => matAdd (matScale s.toInt (blocks base)) (gatherSparse rest blocks)

/-- Dense `Z_T` linear combination over `0 .. numBlocks - 1`. -/
def gatherDense (numBlocks : Nat) (coeff : Nat → Int) (blocks : Nat → BlockMat) : BlockMat :=
  fun i j => finSum numBlocks (fun idx => coeff idx * blocks idx i j)

/-- Every base index in `row` is strictly less than `bound`. -/
def RowInBounds (bound : Nat) (row : SparseRow) : Prop :=
  ∀ p, p ∈ row → p.1 < bound

theorem gatherSparse_eq_gatherDense (numBlocks : Nat) (row : SparseRow)
    (blocks : Nat → BlockMat) (hb : RowInBounds numBlocks row) :
    ∀ i j, gatherSparse row blocks i j = gatherDense numBlocks (denseCoeff row) blocks i j := by
  induction row with
  | nil =>
    intro i j
    simp only [gatherSparse, matZero, gatherDense, denseCoeff, Int.zero_mul]
    rw [finSum_zero]
  | cons hd tl ih =>
    rcases hd with ⟨base, s⟩
    have hbase : base < numBlocks := hb (base, s) (List.Mem.head tl)
    have htl : RowInBounds numBlocks tl := fun p hp => hb p (List.Mem.tail (base, s) hp)
    intro i j
    simp only [gatherSparse, matAdd, matScale, gatherDense, denseCoeff]
    rw [ih htl i j]
    simp only [gatherDense]
    have hdist : ∀ idx, ((if base = idx then s.toInt else 0) + denseCoeff tl idx) * blocks idx i j =
        (if base = idx then s.toInt * blocks base i j else 0) +
        denseCoeff tl idx * blocks idx i j := by
      intro idx
      by_cases h : base = idx
      · subst h; simp [Int.add_mul]
      · simp [h]
    rw [finSum_congr numBlocks _ _ (fun idx _ => hdist idx)]
    rw [finSum_add]
    rw [finSum_single numBlocks base (s.toInt * blocks base i j) hbase]

/-- Sparse scatter contribution of a single product `M` through `wtblRow` to output block `c`. -/
def scatterRowToBlock : SparseRow → BlockMat → Nat → BlockMat
  | [], _, _ => matZero
  | (base, s) :: rest, M, c =>
    matAdd (if base = c then matScale s.toInt M else matZero) (scatterRowToBlock rest M c)

theorem scatterRowToBlock_eq_dense (row : SparseRow) (M : BlockMat) (c : Nat) :
    ∀ i j, scatterRowToBlock row M c i j = denseCoeff row c * M i j := by
  induction row with
  | nil =>
    intro i j
    simp [scatterRowToBlock, matZero, denseCoeff]
  | cons hd tl ih =>
    rcases hd with ⟨base, s⟩
    intro i j
    simp only [scatterRowToBlock, matAdd, denseCoeff]
    rw [ih i j]
    by_cases h : base = c
    · subst h
      simp [matScale, Int.add_mul]
    · simp [h, matZero]

/-- Sparse FMM evaluation over `R` ranks using compact `(UTBL, VTBL, WTBL)` tables. -/
def evalSparseFmm (B : Nat) :
    Nat → (Nat → SparseRow) → (Nat → SparseRow) → (Nat → SparseRow) →
    (Nat → BlockMat) → (Nat → BlockMat) → Nat → BlockMat
  | 0, _, _, _, _, _, _ => matZero
  | r + 1, utbl, vtbl, wtbl, A, B_mat, c =>
    let M_r := matMul B (gatherSparse (utbl r) A) (gatherSparse (vtbl r) B_mat)
    matAdd (evalSparseFmm B r utbl vtbl wtbl A B_mat c) (scatterRowToBlock (wtbl r) M_r c)

/-- Dense `Z_T` bilinear tensor evaluation over `R` ranks. -/
def evalDenseZT (B : Nat) (R numA numB : Nat)
    (uCoeff vCoeff wCoeff : Nat → Nat → Int)
    (A B_mat : Nat → BlockMat) (c : Nat) : BlockMat :=
  fun i j =>
    finSum R (fun r =>
      wCoeff r c * matMul B (gatherDense numA (uCoeff r) A) (gatherDense numB (vCoeff r) B_mat) i j)

/--
  Main Theorem 2: `sparse_zt_gather_scatter_sound`.
  Evaluating non-commutative `B x B` block bilinear sums over compact signed
  `(base, +-1)` VRAM gather/scatter tables (`UTBL`/`VTBL`/`WTBL`) equals dense
  `Z_T` tensor multiplication for all block sizes `B >= 1`.
-/
theorem sparse_zt_gather_scatter_sound (B R numA numB : Nat) (_hB : 1 ≤ B)
    (utbl vtbl wtbl : Nat → SparseRow)
    (hu : ∀ r, r < R → RowInBounds numA (utbl r))
    (hv : ∀ r, r < R → RowInBounds numB (vtbl r))
    (A B_mat : Nat → BlockMat) (c : Nat) :
    ∀ i j,
      evalSparseFmm B R utbl vtbl wtbl A B_mat c i j =
      evalDenseZT B R numA numB
        (fun r => denseCoeff (utbl r))
        (fun r => denseCoeff (vtbl r))
        (fun r => denseCoeff (wtbl r))
        A B_mat c i j := by
  induction R with
  | zero =>
    intro i j
    simp [evalSparseFmm, evalDenseZT, matZero, finSum]
  | succ r ih =>
    have hu' : ∀ k, k < r → RowInBounds numA (utbl k) :=
      fun k hk => hu k (Nat.lt_succ_of_lt hk)
    have hv' : ∀ k, k < r → RowInBounds numB (vtbl k) :=
      fun k hk => hv k (Nat.lt_succ_of_lt hk)
    have hur : RowInBounds numA (utbl r) := hu r (Nat.lt_succ_self r)
    have hvr : RowInBounds numB (vtbl r) := hv r (Nat.lt_succ_self r)
    intro i j
    simp only [evalSparseFmm, matAdd, evalDenseZT, finSum]
    rw [ih hu' hv' i j]
    simp only [evalDenseZT]
    rw [scatterRowToBlock_eq_dense]
    have hmul :
        matMul B (gatherSparse (utbl r) A) (gatherSparse (vtbl r) B_mat) i j =
        matMul B (gatherDense numA (denseCoeff (utbl r)) A)
                 (gatherDense numB (denseCoeff (vtbl r)) B_mat) i j :=
      matMul_congr B _ _ _ _
        (gatherSparse_eq_gatherDense numA (utbl r) A hur)
        (gatherSparse_eq_gatherDense numB (vtbl r) B_mat hvr)
        i j
    rw [hmul]

/-! ## 3. BF16 (8-bit Significand) and FP32 (24-bit Significand) Exact Integer Envelope -/

/--
  An integer `x` is exactly representable in binary floating-point with `p`-bit
  significand precision (BF16: `p = 8`, FP32: `p = 24`) iff `|x| = m * 2^e`
  for some unsigned significand `m < 2^p` and exponent `e : Nat`.
-/
def ExactBinFloat (p : Nat) (x : Int) : Prop :=
  ∃ m e : Nat, m < 2 ^ p ∧ x.natAbs = m * 2 ^ e

theorem exactBinFloat_of_natAbs_le_pow (p : Nat) (hp : 1 ≤ p) (x : Int)
    (hle : x.natAbs ≤ 2 ^ p) : ExactBinFloat p x := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact ⟨x.natAbs, 0, hlt, (Nat.mul_one x.natAbs).symm⟩
  · cases p with
    | zero => cases hp
    | succ p' =>
      refine ⟨2 ^ p', 1, ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_add_of_pos_right (Nat.two_pow_pos p')
      · rw [heq, Nat.pow_succ, Nat.pow_one]

theorem natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

theorem natAbs_finSum_le (n bound : Nat) (f : Nat → Int)
    (hf : ∀ t, t < n → (f t).natAbs ≤ bound) :
    (finSum n f).natAbs ≤ n * bound := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := natAbs_add_le (finSum n f) (f n)
    have h2 := ih (fun t ht => hf t (Nat.lt_succ_of_lt ht))
    have h3 := hf n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

theorem gatherSparse_natAbs_le (row : SparseRow) (blocks : Nat → BlockMat)
    (hunit : ∀ idx i j, (blocks idx i j).natAbs ≤ 1) :
    ∀ i j, (gatherSparse row blocks i j).natAbs ≤ row.length := by
  induction row with
  | nil =>
    intro i j
    simp [gatherSparse, matZero]
  | cons hd tl ih =>
    rcases hd with ⟨base, s⟩
    intro i j
    simp only [gatherSparse, matAdd, matScale, List.length_cons]
    have h1 := natAbs_add_le (s.toInt * blocks base i j) (gatherSparse tl blocks i j)
    have hs : s.toInt.natAbs = 1 := by cases s <;> rfl
    have hmul : (s.toInt * blocks base i j).natAbs ≤ 1 := by
      rw [Int.natAbs_mul, hs, Nat.one_mul]
      exact hunit base i j
    have h2 := ih i j
    omega

theorem matMul_natAbs_le (B fu fv : Nat) (X Y : BlockMat)
    (hX : ∀ i j, (X i j).natAbs ≤ fu) (hY : ∀ i j, (Y i j).natAbs ≤ fv) :
    ∀ i j, (matMul B X Y i j).natAbs ≤ B * (fu * fv) := by
  intro i j
  unfold matMul
  apply natAbs_finSum_le B (fu * fv)
  intro k _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hX i k) (hY k j)

/--
  Main Theorem 3: `bf16_exact_int_envelope`.
  When input blocks have entries in `{-1, 0, +1}` and `Z_T` gather fan-ins satisfy
  `uRow.length ≤ 256` and `vRow.length ≤ 256`, every gathered operand is exact in
  both BF16 (`p = 8`) and FP32 (`p = 24`). Moreover, their `B x B` block product
  is exact in FP32 whenever `B * uRow.length * vRow.length ≤ 2^24` (and exact in
  BF16 whenever `B * uRow.length * vRow.length ≤ 2^8`).
-/
theorem bf16_exact_int_envelope (B : Nat) (uRow vRow : SparseRow)
    (A B_mat : Nat → BlockMat)
    (hA : ∀ idx i j, (A idx i j).natAbs ≤ 1)
    (hB : ∀ idx i j, (B_mat idx i j).natAbs ≤ 1)
    (hu_fan : uRow.length ≤ 256) (hv_fan : vRow.length ≤ 256)
    (hfp32_acc : B * (uRow.length * vRow.length) ≤ 2 ^ 24) :
    (∀ i j, ExactBinFloat 8 (gatherSparse uRow A i j) ∧
            ExactBinFloat 24 (gatherSparse uRow A i j)) ∧
    (∀ i j, ExactBinFloat 8 (gatherSparse vRow B_mat i j) ∧
            ExactBinFloat 24 (gatherSparse vRow B_mat i j)) ∧
    (∀ i j, ExactBinFloat 24 (matMul B (gatherSparse uRow A) (gatherSparse vRow B_mat) i j)) ∧
    (B * (uRow.length * vRow.length) ≤ 2 ^ 8 →
      ∀ i j, ExactBinFloat 8 (matMul B (gatherSparse uRow A) (gatherSparse vRow B_mat) i j)) := by
  have hgu := gatherSparse_natAbs_le uRow A hA
  have hgv := gatherSparse_natAbs_le vRow B_mat hB
  have hmul := matMul_natAbs_le B uRow.length vRow.length
    (gatherSparse uRow A) (gatherSparse vRow B_mat) hgu hgv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hle8 : (gatherSparse uRow A i j).natAbs ≤ 2 ^ 8 :=
      Nat.le_trans (hgu i j) hu_fan
    have hle24 : (gatherSparse uRow A i j).natAbs ≤ 2 ^ 24 :=
      Nat.le_trans hle8 (by decide)
    exact ⟨exactBinFloat_of_natAbs_le_pow 8 (by decide) _ hle8,
           exactBinFloat_of_natAbs_le_pow 24 (by decide) _ hle24⟩
  · intro i j
    have hle8 : (gatherSparse vRow B_mat i j).natAbs ≤ 2 ^ 8 :=
      Nat.le_trans (hgv i j) hv_fan
    have hle24 : (gatherSparse vRow B_mat i j).natAbs ≤ 2 ^ 24 :=
      Nat.le_trans hle8 (by decide)
    exact ⟨exactBinFloat_of_natAbs_le_pow 8 (by decide) _ hle8,
           exactBinFloat_of_natAbs_le_pow 24 (by decide) _ hle24⟩
  · intro i j
    exact exactBinFloat_of_natAbs_le_pow 24 (by decide) _
      (Nat.le_trans (hmul i j) hfp32_acc)
  · intro hbf16_acc i j
    exact exactBinFloat_of_natAbs_le_pow 8 (by decide) _
      (Nat.le_trans (hmul i j) hbf16_acc)

/-! ## 4. Exact Finite Multiplication-Count Savings Proofs -/

/-- Exact kernel-checked multiplication savings for Strassen `<2,2,2:7>`: -12.5%, 7 < 8. -/
theorem savings_2x2x2_r7 :
    let schoolbook := 2 * 2 * 2
    let rank := 7
    rank < schoolbook ∧ (schoolbook - rank) * 1000 = 125 * schoolbook := by
  decide

/-- Exact kernel-checked multiplication savings for `<3,4,6:54>`: -25.0%, 54 < 72. -/
theorem savings_3x4x6_r54 :
    let schoolbook := 3 * 4 * 6
    let rank := 54
    rank < schoolbook ∧ (schoolbook - rank) * 1000 = 250 * schoolbook := by
  decide

/-- Exact kernel-checked multiplication savings for `<3,5,6:68>`: -24.4% (24.444...%), 68 < 90. -/
theorem savings_3x5x6_r68 :
    let schoolbook := 3 * 5 * 6
    let rank := 68
    rank < schoolbook ∧
    244 * schoolbook < (schoolbook - rank) * 1000 ∧
    (schoolbook - rank) * 1000 < 245 * schoolbook ∧
    (schoolbook - rank) * 1000 - 244 * schoolbook < 245 * schoolbook - (schoolbook - rank) * 1000 := by
  decide

/-- Exact kernel-checked multiplication savings for `<5,5,6:110>`: -26.7% (26.666...%), 110 < 150. -/
theorem savings_5x5x6_r110 :
    let schoolbook := 5 * 5 * 6
    let rank := 110
    rank < schoolbook ∧
    266 * schoolbook < (schoolbook - rank) * 1000 ∧
    (schoolbook - rank) * 1000 < 267 * schoolbook ∧
    267 * schoolbook - (schoolbook - rank) * 1000 < (schoolbook - rank) * 1000 - 266 * schoolbook := by
  decide

/-! ## 5. Literal Broken-Model Negative Controls -/

/-- Strassen `<2,2,2:7>` compact signed gather/scatter tables (block indices 0..3). -/
def strassenU : Nat → SparseRow
  | 0 => [(0, Sign.pos), (3, Sign.pos)]
  | 1 => [(2, Sign.pos), (3, Sign.pos)]
  | 2 => [(0, Sign.pos)]
  | 3 => [(3, Sign.pos)]
  | 4 => [(0, Sign.pos), (1, Sign.pos)]
  | 5 => [(2, Sign.pos), (0, Sign.neg)]
  | 6 => [(1, Sign.pos), (3, Sign.neg)]
  | _ => []

def strassenV : Nat → SparseRow
  | 0 => [(0, Sign.pos), (3, Sign.pos)]
  | 1 => [(0, Sign.pos)]
  | 2 => [(1, Sign.pos), (3, Sign.neg)]
  | 3 => [(2, Sign.pos), (0, Sign.neg)]
  | 4 => [(3, Sign.pos)]
  | 5 => [(0, Sign.pos), (1, Sign.pos)]
  | 6 => [(2, Sign.pos), (3, Sign.pos)]
  | _ => []

def strassenW : Nat → SparseRow
  | 0 => [(0, Sign.pos), (3, Sign.pos)]
  | 1 => [(2, Sign.pos), (3, Sign.neg)]
  | 2 => [(1, Sign.pos), (3, Sign.pos)]
  | 3 => [(0, Sign.pos), (2, Sign.pos)]
  | 4 => [(0, Sign.neg), (1, Sign.pos)]
  | 5 => [(3, Sign.pos)]
  | 6 => [(0, Sign.pos)]
  | _ => []

/-- Helper scalar `1 x 1` block containing integer `v` at `(0, 0)`. -/
def scalarBlock (v : Int) : BlockMat := fun i j => if i = 0 ∧ j = 0 then v else 0

/--
  Negative Control 1: `neg_ctrl_dropped_product_breaks_identity`.
  Evaluating only 6 of the 7 Strassen products (dropping `M_7`, index 6) breaks
  the `2 x 2` matrix multiplication identity on concrete `A = [[0,1],[0,0]]`,
  `B = [[0,0],[1,0]]` (whose true `(0,0)` output block is `1`, not `0`).
-/
theorem neg_ctrl_dropped_product_breaks_identity :
    let A : Nat → BlockMat := fun idx => if idx = 1 then scalarBlock 1 else matZero
    let B_mat : Nat → BlockMat := fun idx => if idx = 2 then scalarBlock 1 else matZero
    evalSparseFmm 1 6 strassenU strassenV strassenW A B_mat 0 0 0 ≠
    evalSparseFmm 1 7 strassenU strassenV strassenW A B_mat 0 0 0 := by
  decide

/--
  Negative Control 2: `neg_ctrl_grid_stride_skip_misses_tile`.
  A broken persistent grid that advances by stride `gx + 1` instead of `gx`
  (here `gx = 2`, `R = 2`, `mt_shift = 1`, `total_rmt = 4`) skips valid tile
  `(r = 1, mt = 0)` (`wm = 2`) for every CTA `cta < 2` and every `step`.
-/
theorem neg_ctrl_grid_stride_skip_misses_tile :
    let gx := 2
    let R := 2
    let mt_shift := 1
    let missed_wm := encodeTile mt_shift 1 0
    missed_wm < R * mtB mt_shift ∧
    ∀ cta step : Nat, cta < gx → cta + step * (gx + 1) ≠ missed_wm := by
  refine ⟨by decide, ?_⟩
  intro cta step hcta hEq
  unfold encodeTile mtB at hEq
  omega

/--
  Negative Control 3: `neg_ctrl_sign_flip_breaks_post`.
  Flipping the sign of `WTBL[6]` from `+1` to `-1` in post-scatter causes
  sparse evaluation to disagree with the dense `Z_T` reference tensor.
-/
theorem neg_ctrl_sign_flip_breaks_post :
    let A : Nat → BlockMat := fun idx => if idx = 1 then scalarBlock 1 else matZero
    let B_mat : Nat → BlockMat := fun idx => if idx = 2 then scalarBlock 1 else matZero
    let brokenW : Nat → SparseRow := fun r =>
      if r = 6 then [(0, Sign.neg)] else strassenW r
    evalSparseFmm 1 7 strassenU strassenV brokenW A B_mat 0 0 0 ≠
    evalDenseZT 1 7 4 4
      (fun r => denseCoeff (strassenU r))
      (fun r => denseCoeff (strassenV r))
      (fun r => denseCoeff (strassenW r))
      A B_mat 0 0 0 := by
  decide

/--
  Negative Control 4: `neg_ctrl_bf16_257_loses_lsb`.
  Integer `257 = 2^8 + 1` is NOT exactly representable in BF16 (8-bit significand):
  any `m < 256` with `m * 2^e = 257` is impossible because `257` is odd and `>= 256`.
-/
theorem neg_ctrl_bf16_257_loses_lsb : ¬ ExactBinFloat 8 257 := by
  intro ⟨m, e, hm, heq⟩
  cases e with
  | zero =>
    simp at heq
    omega
  | succ e' =>
    have heven : (m * 2 ^ (e' + 1)) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left (m * 2 ^ e') 2
    have hodd : (257 : Int).natAbs % 2 = 1 := by decide
    rw [heq] at hodd
    omega

end BatchedFmmGpuSchedule

/-! ## 6. Axiom Audit (`#print axioms` on every main theorem and negative control) -/

#print axioms BatchedFmmGpuSchedule.batched_grid_bijection
#print axioms BatchedFmmGpuSchedule.sparse_zt_gather_scatter_sound
#print axioms BatchedFmmGpuSchedule.bf16_exact_int_envelope
#print axioms BatchedFmmGpuSchedule.savings_2x2x2_r7
#print axioms BatchedFmmGpuSchedule.savings_3x4x6_r54
#print axioms BatchedFmmGpuSchedule.savings_3x5x6_r68
#print axioms BatchedFmmGpuSchedule.savings_5x5x6_r110
#print axioms BatchedFmmGpuSchedule.neg_ctrl_dropped_product_breaks_identity
#print axioms BatchedFmmGpuSchedule.neg_ctrl_grid_stride_skip_misses_tile
#print axioms BatchedFmmGpuSchedule.neg_ctrl_sign_flip_breaks_post
#print axioms BatchedFmmGpuSchedule.neg_ctrl_bf16_257_loses_lsb
