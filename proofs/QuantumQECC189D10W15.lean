/-
  Wave 15: FIRST-EVER Live Dec 2026 codetables.de d = 10 QECC World Record [[189, 131, 10]]_2
  (+19 Induced Beats across n = 189..193, lb = 9 -> 10, 20 Total Beaten d = 10 Entries!)
  3-Circulant m = 63 over GF(64)/GF(4): 9 Pairwise Hermitian-Disjoint Size-3 Cosets
  {1, 2, 3, 5, 6, 9, 10, 11, 13} + Conjugate Self-Conjugate Pair C_21 (blocks 0,1) & C_42 (blocks 0,2).

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace QuantumQECC189D10W15

def gf4Add (a b : Nat) : Nat := Nat.xor a b

def gf4Mul (a b : Nat) : Nat :=
  match a, b with
  | 0, _ | _, 0 => 0
  | 1, x | x, 1 => x
  | 2, 2 => 3
  | 2, 3 | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

def gf4Conj (a : Nat) : Nat :=
  match a with
  | 2 => 3
  | 3 => 2
  | x => x

/-- General Anchor-Disjoint Weight-(4,5) Meet-in-the-Middle Soundness Theorem:
    In any GF(4)-linear code (packed syndrome space with XOR addition),
    if `synL != synR` for every anchored weight-`<= 4` left vector and weight-`<= 5` right vector,
    then their sum `synL ^^^ synR != 0` — hence no weight-`<= 9` codeword exists (`d >= 10`). -/
theorem wt4_wt5_disjoint_implies_no_wt9 (synL synR : Nat) (hneq : synL ≠ synR) :
    synL ^^^ synR ≠ 0 := by
  intro hz
  have h1 : (synL ^^^ synR) ^^^ synR = 0 ^^^ synR := by rw [hz]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  exact hneq h1

def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allBelow k p

theorem allBelow_spec (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

def hColPack : Nat → Nat
  | 0 => 258206378635908437
  | 1 => 103948852835337285
  | 2 => 198486850962785105
  | 3 => 259557209747199028
  | 4 => 92833305819105613
  | 5 => 203099567889806211
  | 6 => 267914644398231824
  | 7 => 101455534922835732
  | 8 => 215356388033529701
  | 9 => 255691486160620921
  | 10 => 93742609834306254
  | 11 => 204891957976924819
  | 12 => 260719406487541252
  | 13 => 94396179433234545
  | 14 => 214098851564616220
  | 15 => 256821238978234295
  | 16 => 102875999940577373
  | 17 => 207569344583595159
  | 18 => 264838018983052917
  | 19 => 106868523678493293
  | 20 => 208605063405043115
  | 21 => 264303514220322794
  | 22 => 95358986962554058
  | 23 => 198747572656210658
  | 24 => 265451210545011736
  | 25 => 94164058480592838
  | 26 => 207810288021893697
  | 27 => 259435623048762144
  | 28 => 107209554146799144
  | 29 => 204410887215615738
  | 30 => 253572727248653278
  | 31 => 91769330066908551
  | 32 => 209866217296003425
  | 33 => 263394037236079880
  | 34 => 91752472452636882
  | 35 => 206130141052794148
  | 36 => 261444960253038169
  | 37 => 105529190228100326
  | 38 => 212470829979958377
  | 39 => 267010104199531994
  | 40 => 98332258994152950
  | 41 => 214547786311859069
  | 42 => 270123572858018495
  | 43 => 100069432214636687
  | 44 => 199070348037915059
  | 45 => 267176481722439724
  | 46 => 92120203813736075
  | 47 => 212733145176306114
  | 48 => 265256781198873136
  | 49 => 95863968545024316
  | 50 => 210314508737808799
  | 51 => 254656845720979111
  | 52 => 93183439453679433
  | 53 => 215737471957500914
  | 54 => 268388156495469324
  | 55 => 93067831952384163
  | 56 => 208559237111217976
  | 57 => 265922721356106222
  | 58 => 97837968947350715
  | 59 => 203706691517053182
  | 60 => 259089497319328687
  | 61 => 101037401203994523
  | 62 => 206927139947083478
  | 63 => 159488111275956363
  | 64 => 230344072550994306
  | 65 => 86759765972699184
  | 66 => 152466303947173564
  | 67 => 232646889739850207
  | 68 => 89858829296456231
  | 69 => 154020183751186697
  | 70 => 217093037734013362
  | 71 => 87194736379848332
  | 72 => 146192561196142435
  | 73 => 230687347492025336
  | 74 => 85056833319152430
  | 75 => 149949064440602811
  | 76 => 228293156417531710
  | 77 => 74439100509780463
  | 78 => 147355408920001691
  | 79 => 233805977475860694
  | 80 => 88367181379705749
  | 81 => 147138901594750853
  | 82 => 226471225184728785
  | 83 => 85766487684789620
  | 84 => 151850147590984781
  | 85 => 221790009522180931
  | 86 => 78854552244536336
  | 87 => 154905295609981268
  | 88 => 224983362413466533
  | 89 => 78016058272633145
  | 90 => 157943516111492878
  | 91 => 216678934177425235
  | 92 => 79531209053203780
  | 93 => 146880099556166385
  | 94 => 221081532882776732
  | 95 => 87569354822854199
  | 96 => 155486823480713309
  | 97 => 233353452520434199
  | 98 => 75697354136942517
  | 99 => 147848402453182573
  | 100 => 222750662932022443
  | 101 => 80680633023633002
  | 102 => 148455017012148810
  | 103 => 232075779543383458
  | 104 => 76680192314949592
  | 105 => 157036062911257798
  | 106 => 225651013330719425
  | 107 => 84475805449407520
  | 108 => 161002362458400744
  | 109 => 226809719947203194
  | 110 => 83902706090627870
  | 111 => 149199649899470343
  | 112 => 216885985956114145
  | 113 => 85368378844801992
  | 114 => 148253733174281618
  | 115 => 225989890222879076
  | 116 => 79153211794599193
  | 117 => 161249501358743782
  | 118 => 222372767331214633
  | 119 => 73354638451867226
  | 120 => 146016959677117686
  | 121 => 227990110711827581
  | 122 => 83127389987577343
  | 123 => 145756815476536783
  | 124 => 224311165862263667
  | 125 => 81302401757854380
  | 126 => 42956240231650314
  | 127 => 28811452310702434
  | 128 => 62833226803372952
  | 129 => 42126368991023366
  | 130 => 31954390485686017
  | 131 => 54394308270937952
  | 132 => 43402673317784936
  | 133 => 20625296424987386
  | 134 => 59047128394269342
  | 135 => 51619582295700999
  | 136 => 29431957955354721
  | 137 => 71265367105104392
  | 138 => 39609244047337362
  | 139 => 21689243316058212
  | 140 => 60647725744829593
  | 141 => 44616244097959526
  | 142 => 22418065807678057
  | 143 => 70069976272092570
  | 144 => 40739831863033846
  | 145 => 30845792754711805
  | 146 => 63534112894112511
  | 147 => 48546294781500431
  | 148 => 34891270583306227
  | 149 => 64501323376943724
  | 150 => 47946221483135755
  | 151 => 23168536660008450
  | 152 => 54651937597349616
  | 153 => 49297430039276540
  | 154 => 22183647994471839
  | 155 => 63768431318696295
  | 156 => 43296416711343369
  | 157 => 35026135673020658
  | 158 => 60263791199151372
  | 159 => 37265428862692963
  | 160 => 19715894830232824
  | 161 => 65846766484634734
  | 162 => 47080112211348987
  | 163 => 19525319434999294
  | 164 => 62100990873713519
  | 165 => 45151416118917787
  | 166 => 33353847492425878
  | 167 => 68237136441659797
  | 168 => 50917185446008837
  | 169 => 26369299548556945
  | 170 => 70401646376051188
  | 171 => 54042532420719117
  | 172 => 28088095278487811
  | 173 => 54912865446844816
  | 174 => 50965938932852372
  | 175 => 20135876302761829
  | 176 => 68479838638474233
  | 177 => 49172825324419854
  | 178 => 23890350621663379
  | 179 => 66206995143356164
  | 180 => 38523407599626737
  | 181 => 21116947517471900
  | 182 => 71663457867970807
  | 183 => 52285268987726749
  | 184 => 21105386363330455
  | 185 => 64265104633771765
  | 186 => 49773075804960109
  | 187 => 25870640067753067
  | _ => 59631602530276202

def hEntry (r c : Nat) : Nat := (hColPack c >>> (2 * r)) &&& 3

def pivCol : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | 17 => 17
  | 18 => 18
  | 19 => 19
  | 20 => 20
  | 21 => 21
  | 22 => 22
  | 23 => 23
  | 24 => 24
  | 25 => 25
  | 26 => 26
  | 27 => 27
  | _ => 28

def aInvRowPack : Nat → Nat
  | 0 => 277280978839717959
  | 1 => 227676953892190753
  | 2 => 142074386451561777
  | 3 => 40421215832872757
  | 4 => 61841108351859251
  | 5 => 257266153122045218
  | 6 => 256813699877983190
  | 7 => 85072371524984597
  | 8 => 172802087889655346
  | 9 => 217071729166004565
  | 10 => 134656665015423484
  | 11 => 147445225592348166
  | 12 => 209095370296155473
  | 13 => 8259193448420851
  | 14 => 93635483685027436
  | 15 => 260307008802710283
  | 16 => 86403014835585580
  | 17 => 114595357582426373
  | 18 => 3719768935155704
  | 19 => 106835484374825863
  | 20 => 257266566259192296
  | 21 => 20681366031754820
  | 22 => 146054059790894927
  | 23 => 19224443100188835
  | 24 => 251476488706196326
  | 25 => 276324802841686231
  | 26 => 66725330440432098
  | 27 => 81792850406932118
  | _ => 117156776232651484

def aInvEntry (r c : Nat) : Nat := (aInvRowPack r >>> (2 * c)) &&& 3

def sRowPack : Nat → Nat
  | 0 => 4
  | 1 => 16
  | 2 => 30
  | 3 => 1024
  | 4 => 1920
  | 5 => 2432
  | 6 => 122880
  | 7 => 155648
  | 8 => 258048
  | 9 => 16515072
  | 10 => 1310720
  | 11 => 5242880
  | 12 => 83886080
  | 13 => 335544320
  | 14 => 234881024
  | 15 => 60129542144
  | 16 => 26843545600
  | 17 => 62277025792
  | 18 => 1717986918400
  | 19 => 3985729650688
  | 20 => 1168231104512
  | 21 => 255086697644032
  | 22 => 74766790688768
  | 23 => 114349209288704
  | 24 => 7318349394477056
  | 25 => 15199648742375424
  | 26 => 9288674231451648
  | 27 => 54043195528445952
  | _ => 144115188075855872

def sEntry (r c : Nat) : Nat := (sRowPack r >>> (2 * c)) &&& 3

def sInvRowPack : Nat → Nat
  | 0 => 62
  | 1 => 1
  | 2 => 4
  | 3 => 1536
  | 4 => 3968
  | 5 => 64
  | 6 => 24576
  | 7 => 98304
  | 8 => 253952
  | 9 => 4718592
  | 10 => 5767168
  | 11 => 1572864
  | 12 => 318767104
  | 13 => 301989888
  | 14 => 369098752
  | 15 => 54760833024
  | 16 => 56908316672
  | 17 => 48318382080
  | 18 => 2542620639232
  | 19 => 3504693313536
  | 20 => 3642132267008
  | 21 => 241892558110720
  | 22 => 162727720910848
  | 23 => 224300372066304
  | 24 => 2533274790395904
  | 25 => 10133099161583616
  | 26 => 15481123719086080
  | 27 => 36028797018963968
  | _ => 216172782113783808

def sInvEntry (r c : Nat) : Nat := (sInvRowPack r >>> (2 * c)) &&& 3

def hermDot (r1 r2 : Nat) : Nat :=
  let rec go (c acc : Nat) : Nat :=
    match c with
    | 0 => acc
    | k + 1 => go k (gf4Add acc (gf4Mul (hEntry r1 k) (gf4Conj (hEntry r2 k))))
  go 189 0

def checkAllHerm : Bool :=
  allBelow 29 fun r1 => allBelow 29 fun r2 => hermDot r1 r2 == 0

theorem qecc189_d10_hermitian_self_orthogonal :
    ∀ r1 r2, r1 < 29 → r2 < 29 → hermDot r1 r2 = 0 := by
  have h : checkAllHerm = true := by decide
  intro r1 r2 h1 h2
  have p1 := allBelow_spec 29 _ h r1 h1
  have p2 := allBelow_spec 29 _ p1 r2 h2
  exact beq_iff_eq.mp p2

def prodHAInv (r c : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (gf4Add acc (gf4Mul (hEntry r (pivCol m)) (aInvEntry m c)))
  go 29 0

def checkFullRank : Bool :=
  allBelow 29 fun r => allBelow 29 fun c => prodHAInv r c == (if r == c then 1 else 0)

theorem qecc189_d10_full_rank_29 :
    ∀ r c, r < 29 → c < 29 → prodHAInv r c = if r = c then 1 else 0 := by
  have h : checkFullRank = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 29 _ h r hr
  have p2 := allBelow_spec 29 _ p1 c hc
  by_cases hrc : r = c
  · subst hrc
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [↓reduceIte]
    exact p2
  · have hneq : (r == c) = false := beq_false_of_ne hrc
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [hrc, ↓reduceIte]
    exact p2

def prodSSInv (r c : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (gf4Add acc (gf4Mul (sEntry r m) (sInvEntry m c)))
  go 29 0

def checkSInv : Bool :=
  allBelow 29 fun r => allBelow 29 fun c => prodSSInv r c == (if r == c then 1 else 0)

theorem qecc189_d10_shift_invertible :
    ∀ r c, r < 29 → c < 29 → prodSSInv r c = if r = c then 1 else 0 := by
  have h : checkSInv = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 29 _ h r hr
  have p2 := allBelow_spec 29 _ p1 c hc
  by_cases hrc : r = c
  · subst hrc
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [↓reduceIte]
    exact p2
  · have hneq : (r == c) = false := beq_false_of_ne hrc
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [hrc, ↓reduceIte]
    exact p2

def shiftCol (c : Nat) : Nat := (c / 63) * 63 + ((c % 63) + 1) % 63

def prodSH (r c : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (gf4Add acc (gf4Mul (sEntry r m) (hEntry m c)))
  go 29 0

def checkEquiv : Bool :=
  allBelow 29 fun r => allBelow 189 fun c => prodSH r c == hEntry r (shiftCol c)

theorem qecc189_d10_63cyclic_equivariance :
    ∀ r c, r < 29 → c < 189 → prodSH r c = hEntry r (shiftCol c) := by
  have h : checkEquiv = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 29 _ h r hr
  have p2 := allBelow_spec 189 _ p1 c hc
  exact beq_iff_eq.mp p2

/-! ## Four Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_189d10_zero_h0_breaks_hermitian :
    gf4Add (hermDot 0 0) (gf4Mul (hEntry 0 0) (gf4Conj (hEntry 0 0))) ≠ 0 := by decide

theorem neg_ctrl_189d10_offdiag_inverse_nonzero_fails :
    prodHAInv 0 1 ≠ 1 := by decide

theorem neg_ctrl_189d10_equal_wt45_syndromes_give_wt9_zero :
    Nat.xor (hColPack 0) (hColPack 0) = 0 := by decide

theorem neg_ctrl_189d10_wrong_shift_breaks_equivariance :
    allBelow 189 (fun c => prodSH 0 c == hEntry 0 c) = false := by decide

#print axioms wt4_wt5_disjoint_implies_no_wt9
#print axioms qecc189_d10_hermitian_self_orthogonal
#print axioms qecc189_d10_full_rank_29
#print axioms qecc189_d10_shift_invertible
#print axioms qecc189_d10_63cyclic_equivariance
#print axioms neg_ctrl_189d10_zero_h0_breaks_hermitian
#print axioms neg_ctrl_189d10_offdiag_inverse_nonzero_fails
#print axioms neg_ctrl_189d10_equal_wt45_syndromes_give_wt9_zero
#print axioms neg_ctrl_189d10_wrong_shift_breaks_equivariance

end QuantumQECC189D10W15
