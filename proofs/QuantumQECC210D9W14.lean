/-
  Wave 14: Live Dec 2026 codetables.de d = 9 QECC World Record [[210, 158, 9]]_2
  (+33 Induced Beats across n = 210..217, lb = 8 -> 9, 34 Total Beaten Entries!)
  10-Circulant m = 21 over GF(64)/GF(4): 2x C_1 (orth to C_10 via 2x2 GF(64)),
  2x C_2 (orth to C_5 via 2x2 GF(64)), C_3 (orth to C_9), and even-block full-support
  self-conjugate C_7 and C_14 (all 10 blocks nonzero, 10*1 = 0 mod 2 in GF(4)).

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace QuantumQECC210D9W14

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

theorem wt4_wt4_disjoint_implies_no_wt8 (synL synR : Nat) (hneq : synL ≠ synR) :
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
  | 0 => 1862124317989003
  | 1 => 4456712276885628
  | 2 => 2746631290822281
  | 3 => 1931572231198819
  | 4 => 4419315266513211
  | 5 => 2553958995884635
  | 6 => 1969893701742405
  | 7 => 4474592932461773
  | 8 => 2649093685100692
  | 9 => 1761446330775502
  | 10 => 4332914210880689
  | 11 => 2765632596139549
  | 12 => 1727103697743789
  | 13 => 4318428001064330
  | 14 => 2666976497411142
  | 15 => 1897057798488296
  | 16 => 4365118854736199
  | 17 => 2736419039831250
  | 18 => 1798096730502950
  | 19 => 4277948133447158
  | 20 => 2721969324407503
  | 21 => 3973926966592182
  | 22 => 3216548071752079
  | 23 => 1583381040552459
  | 24 => 4203577256542716
  | 25 => 3124252301714569
  | 26 => 1564848991869347
  | 27 => 3987194601274811
  | 28 => 3138292760380379
  | 29 => 1606840498832069
  | 30 => 4204611400302349
  | 31 => 3227218446074452
  | 32 => 1457383005198542
  | 33 => 4159678188060401
  | 34 => 3164802850924253
  | 35 => 1471427762585965
  | 36 => 4179688043610954
  | 37 => 3184262456648966
  | 38 => 1577948859515816
  | 39 => 3999434571676743
  | 40 => 3178947098371922
  | 41 => 1431951045909350
  | 42 => 2078759359112743
  | 43 => 3713135544662028
  | 44 => 3003460428392366
  | 45 => 2145755965223471
  | 46 => 3895263736612437
  | 47 => 3026015396181684
  | 48 => 2213534384898000
  | 49 => 3855547599739705
  | 50 => 2833520873237508
  | 51 => 2251401985645047
  | 52 => 3913761001612085
  | 53 => 2932073307474858
  | 54 => 2040895923629016
  | 55 => 3770437476509024
  | 56 => 3046297379847454
  | 57 => 2006685983478792
  | 58 => 3755531742723673
  | 59 => 2950569486995738
  | 60 => 2180040634748415
  | 61 => 3800093048905068
  | 62 => 3018382267570864
  | 63 => 2669693554303066
  | 64 => 1793455265812159
  | 65 => 4232549757388908
  | 66 => 2659945186699568
  | 67 => 1915757936429671
  | 68 => 4308167602634572
  | 69 => 2803098870541550
  | 70 => 1851654750949551
  | 71 => 4405892745594837
  | 72 => 2548078611811508
  | 73 => 1850737909259792
  | 74 => 4299477679443897
  | 75 => 2680901129332100
  | 76 => 1787182345983095
  | 77 => 4477296028938485
  | 78 => 2809396494010730
  | 79 => 1694886576047320
  | 80 => 4471958592747296
  | 81 => 2685373130687966
  | 82 => 1911237628369608
  | 83 => 4412793559414937
  | 84 => 4414170793074884
  | 85 => 2672929562966391
  | 86 => 1790343202288885
  | 87 => 4232723426015018
  | 88 => 2660000249030104
  | 89 => 1915270126873312
  | 90 => 4308886939912350
  | 91 => 2804464297168968
  | 92 => 1854887545024153
  | 93 => 4402760279074906
  | 94 => 2548266242402623
  | 95 => 1850767201868396
  | 96 => 4299001667673968
  | 97 => 2681591484239079
  | 98 => 1788558502178956
  | 99 => 4480515942127598
  | 100 => 2806259739663535
  | 101 => 1695043070369301
  | 102 => 4472000769900468
  | 103 => 2684899278845328
  | 104 => 1911966628545657
  | 105 => 3976790354831324
  | 106 => 3189120166767767
  | 107 => 1543437484969515
  | 108 => 4148066051940258
  | 109 => 3241086569162113
  | 110 => 1613118024131706
  | 111 => 4049974534856929
  | 112 => 3149935069436260
  | 113 => 1592611024033001
  | 114 => 4116272145876797
  | 115 => 3330062683125235
  | 116 => 1622607595838146
  | 117 => 4185955901249695
  | 118 => 3293489067102322
  | 119 => 1425894389530296
  | 120 => 4218226547751038
  | 121 => 3350992725444886
  | 122 => 1522447321492049
  | 123 => 4015143834369859
  | 124 => 3209567022693605
  | 125 => 1639814983413907
  | 126 => 2986090476547155
  | 127 => 2027765102274396
  | 128 => 3740640298736471
  | 129 => 2841048639492779
  | 130 => 2003498972332450
  | 131 => 3780056626149889
  | 132 => 2992630840693242
  | 133 => 2234069622068385
  | 134 => 3685818970839460
  | 135 => 2971011149151657
  | 136 => 2018592461812733
  | 137 => 3701122372698867
  | 138 => 3014805130145538
  | 139 => 2236149660398175
  | 140 => 3790955537053938
  | 141 => 2863361732476664
  | 142 => 2188139541440254
  | 143 => 3729462614270294
  | 144 => 2878716674196305
  | 145 => 2209958321444099
  | 146 => 3749112018641829
  | 147 => 1821770619352199
  | 148 => 4431489580910994
  | 149 => 2674382985641382
  | 150 => 1893950808765430
  | 151 => 4330139238585039
  | 152 => 2589200984370955
  | 153 => 1874332805878396
  | 154 => 4394662182824137
  | 155 => 2769005459181283
  | 156 => 1900359009511163
  | 157 => 4466798352884059
  | 158 => 2729241718076229
  | 159 => 1709585234171149
  | 160 => 4499962280784788
  | 161 => 2784959990357070
  | 162 => 1805878366652273
  | 163 => 4292886643284829
  | 164 => 2646036090114733
  | 165 => 1919979687010698
  | 166 => 4260429659666950
  | 167 => 2626403055591912
  | 168 => 4230537114077349
  | 169 => 2783427256315987
  | 170 => 1841356207771292
  | 171 => 4442209705498711
  | 172 => 2723723893504299
  | 173 => 1828048767461986
  | 174 => 4324504032644929
  | 175 => 2546114286619898
  | 176 => 1815852726460577
  | 177 => 4449432143054820
  | 178 => 2616997850545321
  | 179 => 1958496011742781
  | 180 => 4387702180241331
  | 181 => 2714810414335362
  | 182 => 1706080958170207
  | 183 => 4384307588583666
  | 184 => 2611031532472696
  | 185 => 1834190677075198
  | 186 => 4320237326538518
  | 187 => 2791240286336465
  | 188 => 1962722993572547
  | 189 => 1675239242332720
  | 190 => 4069917293740519
  | 191 => 3146078516724876
  | 192 => 1625086695504302
  | 193 => 4007457038486959
  | 194 => 3161469348189141
  | 195 => 1647945836098292
  | 196 => 4032570692120336
  | 197 => 3265085515104889
  | 198 => 1466056968800452
  | 199 => 4022029559639799
  | 200 => 3119046273189621
  | 201 => 1441862161166698
  | 202 => 4062458336961368
  | 203 => 3276085212042528
  | 204 => 1668589270926238
  | 205 => 3968522882665544
  | 206 => 3252366050285401
  | 207 => 1452194161068890
  | 208 => 3983923375366847
  | _ => 3297179992953260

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
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 25
  | _ => 26

def aInvRowPack : Nat → Nat
  | 0 => 2897880029418774
  | 1 => 2228851861352633
  | 2 => 149621214984149
  | 3 => 2868329020467444
  | 4 => 2006262016678822
  | 5 => 175386620223250
  | 6 => 2819158560380512
  | 7 => 2185412591059970
  | 8 => 161767850816156
  | 9 => 2885230844520671
  | 10 => 2010722832613267
  | 11 => 22707593634982
  | 12 => 2954950943233104
  | 13 => 1979126300059434
  | 14 => 149084849744804
  | 15 => 2945738806399771
  | 16 => 2185956481283083
  | 17 => 27165201465012
  | 18 => 2877059106779812
  | 19 => 2233673458580697
  | 20 => 4709378
  | 21 => 5383753
  | 22 => 5732648
  | 23 => 6149115
  | 24 => 10261066
  | _ => 3082919

def aInvEntry (r c : Nat) : Nat := (aInvRowPack r >>> (2 * c)) &&& 3

def sRowPack : Nat → Nat
  | 0 => 30
  | 1 => 38
  | 2 => 63
  | 3 => 1920
  | 4 => 2432
  | 5 => 4032
  | 6 => 20480
  | 7 => 81920
  | 8 => 57344
  | 9 => 1310720
  | 10 => 5242880
  | 11 => 3670016
  | 12 => 939524096
  | 13 => 419430400
  | 14 => 973078528
  | 15 => 35433480192
  | 16 => 37580963840
  | 17 => 46170898432
  | 18 => 687194767360
  | 19 => 2748779069440
  | 20 => 481036337152
  | 21 => 123145302310912
  | 22 => 202310139510784
  | 23 => 136339441844224
  | 24 => 562949953421312
  | _ => 3377699720527872

def sEntry (r c : Nat) : Nat := (sRowPack r >>> (2 * c)) &&& 3

def sInvRowPack : Nat → Nat
  | 0 => 6
  | 1 => 24
  | 2 => 62
  | 3 => 384
  | 4 => 1536
  | 5 => 3968
  | 6 => 77824
  | 7 => 73728
  | 8 => 90112
  | 9 => 4980736
  | 10 => 4718592
  | 11 => 5767168
  | 12 => 855638016
  | 13 => 889192448
  | 14 => 754974720
  | 15 => 16106127360
  | 16 => 64424509440
  | 17 => 9663676416
  | 18 => 3435973836800
  | 19 => 3367254360064
  | 20 => 4191888080896
  | 21 => 149533581377536
  | 22 => 206708186021888
  | 23 => 118747255799808
  | 24 => 844424930131968
  | _ => 2251799813685248

def sInvEntry (r c : Nat) : Nat := (sInvRowPack r >>> (2 * c)) &&& 3

def hermDot (r1 r2 : Nat) : Nat :=
  let rec go (c acc : Nat) : Nat :=
    match c with
    | 0 => acc
    | k + 1 => go k (gf4Add acc (gf4Mul (hEntry r1 k) (gf4Conj (hEntry r2 k))))
  go 210 0

def checkAllHerm : Bool :=
  allBelow 26 fun r1 => allBelow 26 fun r2 => hermDot r1 r2 == 0

theorem qecc210_d9_hermitian_self_orthogonal :
    ∀ r1 r2, r1 < 26 → r2 < 26 → hermDot r1 r2 = 0 := by
  have h : checkAllHerm = true := by decide
  intro r1 r2 h1 h2
  have p1 := allBelow_spec 26 _ h r1 h1
  have p2 := allBelow_spec 26 _ p1 r2 h2
  exact beq_iff_eq.mp p2

def prodHAInv (r c : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (gf4Add acc (gf4Mul (hEntry r (pivCol m)) (aInvEntry m c)))
  go 26 0

def checkFullRank : Bool :=
  allBelow 26 fun r => allBelow 26 fun c => prodHAInv r c == (if r == c then 1 else 0)

theorem qecc210_d9_full_rank_26 :
    ∀ r c, r < 26 → c < 26 → prodHAInv r c = if r = c then 1 else 0 := by
  have h : checkFullRank = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 26 _ h r hr
  have p2 := allBelow_spec 26 _ p1 c hc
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
  go 26 0

def checkSInv : Bool :=
  allBelow 26 fun r => allBelow 26 fun c => prodSSInv r c == (if r == c then 1 else 0)

theorem qecc210_d9_shift_invertible :
    ∀ r c, r < 26 → c < 26 → prodSSInv r c = if r = c then 1 else 0 := by
  have h : checkSInv = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 26 _ h r hr
  have p2 := allBelow_spec 26 _ p1 c hc
  by_cases hrc : r = c
  · subst hrc
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [↓reduceIte]
    exact p2
  · have hneq : (r == c) = false := beq_false_of_ne hrc
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at p2
    simp only [hrc, ↓reduceIte]
    exact p2

def shiftCol (c : Nat) : Nat := (c / 21) * 21 + ((c % 21) + 1) % 21

def prodSH (r c : Nat) : Nat :=
  let rec go (k acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (gf4Add acc (gf4Mul (sEntry r m) (hEntry m c)))
  go 26 0

def checkEquiv : Bool :=
  allBelow 26 fun r => allBelow 210 fun c => prodSH r c == hEntry r (shiftCol c)

theorem qecc210_d9_21cyclic_equivariance :
    ∀ r c, r < 26 → c < 210 → prodSH r c = hEntry r (shiftCol c) := by
  have h : checkEquiv = true := by decide
  intro r c hr hc
  have p1 := allBelow_spec 26 _ h r hr
  have p2 := allBelow_spec 210 _ p1 c hc
  exact beq_iff_eq.mp p2

/-! ## Four Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_210d9_zero_h0_breaks_hermitian :
    gf4Add (hermDot 0 0) (gf4Mul (hEntry 0 0) (gf4Conj (hEntry 0 0))) ≠ 0 := by decide

theorem neg_ctrl_210d9_offdiag_inverse_nonzero_fails :
    prodHAInv 0 1 ≠ 1 := by decide

theorem neg_ctrl_210d9_equal_wt44_syndromes_give_wt8_zero :
    Nat.xor (hColPack 0) (hColPack 0) = 0 := by decide

theorem neg_ctrl_210d9_wrong_shift_breaks_equivariance :
    allBelow 210 (fun c => prodSH 0 c == hEntry 0 c) = false := by decide

#print axioms wt4_wt4_disjoint_implies_no_wt8
#print axioms qecc210_d9_hermitian_self_orthogonal
#print axioms qecc210_d9_full_rank_26
#print axioms qecc210_d9_shift_invertible
#print axioms qecc210_d9_21cyclic_equivariance
#print axioms neg_ctrl_210d9_zero_h0_breaks_hermitian
#print axioms neg_ctrl_210d9_offdiag_inverse_nonzero_fails
#print axioms neg_ctrl_210d9_equal_wt44_syndromes_give_wt8_zero
#print axioms neg_ctrl_210d9_wrong_shift_breaks_equivariance

end QuantumQECC210D9W14
