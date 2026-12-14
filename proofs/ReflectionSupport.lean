/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Copyright 2024-2026 M. Drake Stapleton and Contributors

ReflectionSupport.lean
M. Drake Stapleton (ORCID 0009-0002-6890-7111)

Modified for this paper. The opening namespace contains the logical
fragment of omega-immortal, proofs/OmKernelLaw.lean at
2b4b26eace4a53a9537d23ef28edeff884ad4f8a. It retains the original
definitions and proofs used below. Sections on packing, record layout,
the ledger, and unrelated computations are omitted. The reproduction
notes specify the exact line ranges in the archived upstream source.
The Support namespaces contain the additions, developed with Codex.
All results concern the mathematical models specified here.
-/

namespace OmegaImmortal.OmKernelLaw

-- ============================================================
-- 1. Minimal Frozen Core Logic (Terms, Formulas, Substitution)
-- ============================================================

inductive Term where
  | var (v : Nat)
  | zero
  | succ (t : Term)
  | add (a b : Term)
  deriving DecidableEq

inductive Form where
  | bot
  | eq (a b : Term)
  | imp (p q : Form)
  | reflectPred (reflId : Nat) (arg : Term)
  deriving DecidableEq

def substTerm (v : Nat) (rep : Term) : Term → Term
  | .var w => if w == v then rep else .var w
  | .zero => .zero
  | .succ t => .succ (substTerm v rep t)
  | .add a b => .add (substTerm v rep a) (substTerm v rep b)

def substForm (v : Nat) (rep : Term) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (substTerm v rep a) (substTerm v rep b)
  | .imp p q => .imp (substForm v rep p) (substForm v rep q)
  | .reflectPred rid arg => .reflectPred rid (substTerm v rep arg)

abbrev Env := Nat → Nat

def envUpdate (env : Env) (v : Nat) (val : Nat) : Env :=
  fun w => if w == v then val else env w

def evalTerm (env : Env) : Term → Nat
  | .var w => env w
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .add a b => evalTerm env a + evalTerm env b

def holds (predSem : Nat → Nat → Prop) (env : Env) : Form → Prop
  | .bot => False
  | .eq a b => evalTerm env a = evalTerm env b
  | .imp p q => holds predSem env p → holds predSem env q
  | .reflectPred rid arg => predSem rid (evalTerm env arg)

theorem substTerm_eval (env : Env) (v : Nat) (rep t : Term) :
    evalTerm env (substTerm v rep t) = evalTerm (envUpdate env v (evalTerm env rep)) t := by
  induction t with
  | var w =>
    simp only [substTerm, evalTerm, envUpdate]
    by_cases hw : (w == v) = true
    · simp [hw]
    · simp [hw, evalTerm]
  | zero => rfl
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add a b iha ihb => simp [substTerm, evalTerm, iha, ihb]

theorem substForm_holds (predSem : Nat → Nat → Prop) (env : Env) (v : Nat) (rep : Term) (f : Form) :
    holds predSem env (substForm v rep f) ↔
    holds predSem (envUpdate env v (evalTerm env rep)) f := by
  induction f with
  | bot => simp [substForm, holds]
  | eq a b => simp [substForm, holds, substTerm_eval]
  | imp p q ihp ihq => simp [substForm, holds, ihp, ihq]
  | reflectPred rid arg => simp [substForm, holds, substTerm_eval]

abbrev Digest := List UInt32

structure Reflector where
  reflId    : Nat
  bytecode  : List UInt8
  fuelBound : Nat
  arenaCap  : Nat
  exec      : Nat → Nat → Option Bool   -- exec fuel input -> some verdict | none (trap/timeout)
  arenaUsed : Nat → Nat                 -- static arena footprint in bytes for input

/-- `spec/OMCR01.md` Section 2 record kinds (`1..5`). -/
inductive CrumbKind where
  | theoremCert      -- 1 = THEOREM_CERT
  | soundnessCert    -- 2 = SOUNDNESS_CERT
  | reflectCert      -- 3 = REFLECT_CERT
  | mechanismCert    -- 4 = MECHANISM_CERT
  | refusalTuple     -- 5 = REFUSAL_TUPLE
  deriving DecidableEq

structure SoundnessRecord where
  kind     : CrumbKind
  reflHash : Digest
  reflId   : Nat
  verified : Bool
  deriving DecidableEq

def admitReflectStaticVM
    (hashFn : List UInt8 → Digest)
    (certs : List SoundnessRecord)
    (r : Reflector)
    (expectedHash : Digest)
    (input : Nat) : Prop :=
  hashFn r.bytecode = expectedHash ∧
  (∃ c ∈ certs, c.kind = .soundnessCert ∧ c.reflHash = expectedHash ∧
                c.reflId = r.reflId ∧ c.verified = true) ∧
  r.arenaUsed input ≤ r.arenaCap ∧
  r.exec r.fuelBound input = some true

def CertRegistrySound
    (hashFn : List UInt8 → Digest)
    (certs : List SoundnessRecord)
    (predSem : Nat → Nat → Prop) : Prop :=
  ∀ c ∈ certs,
    c.kind = .soundnessCert →
    c.verified = true →
    ∀ (r : Reflector) (x : Nat),
      hashFn r.bytecode = c.reflHash →
      r.reflId = c.reflId →
      r.arenaUsed x ≤ r.arenaCap →
      r.exec r.fuelBound x = some true →
      predSem c.reflId x

theorem reflect_hash_plus_soundness_cert_sound
    (hashFn : List UInt8 → Digest)
    (certs : List SoundnessRecord)
    (predSem : Nat → Nat → Prop)
    (hReg : CertRegistrySound hashFn certs predSem)
    (r : Reflector) (expectedHash : Digest) (x : Nat)
    (hAdmit : admitReflectStaticVM hashFn certs r expectedHash x) :
    predSem r.reflId x := by
  rcases hAdmit with ⟨hHash, ⟨c, hcMem, hcKind, hcHash, hcId, hcVer⟩, hArena, hExec⟩
  have hMatch : hashFn r.bytecode = c.reflHash := by rw [hHash, hcHash]
  have hPred := hReg c hcMem hcKind hcVer r x hMatch hcId.symm hArena hExec
  rwa [hcId] at hPred

inductive Derivable
    (hashFn : List UInt8 → Digest)
    (certs : List SoundnessRecord) : Form → Prop where
  | ax_k (p q : Form) :
      Derivable hashFn certs (.imp p (.imp q p))
  | ax_s (p q r : Form) :
      Derivable hashFn certs (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | mp {p q : Form} :
      Derivable hashFn certs (.imp p q) →
      Derivable hashFn certs p →
      Derivable hashFn certs q
  | subst (v : Nat) (rep : Term) {f : Form} :
      Derivable hashFn certs f →
      Derivable hashFn certs (substForm v rep f)
  | eq_refl (a : Term) :
      Derivable hashFn certs (.eq a a)
  | eq_symm {a b : Term} :
      Derivable hashFn certs (.eq a b) →
      Derivable hashFn certs (.eq b a)
  | eq_trans {a b c : Term} :
      Derivable hashFn certs (.eq a b) →
      Derivable hashFn certs (.eq b c) →
      Derivable hashFn certs (.eq a c)
  | eq_cong_succ {a b : Term} :
      Derivable hashFn certs (.eq a b) →
      Derivable hashFn certs (.eq (.succ a) (.succ b))
  | eq_cong_add {a1 a2 b1 b2 : Term} :
      Derivable hashFn certs (.eq a1 a2) →
      Derivable hashFn certs (.eq b1 b2) →
      Derivable hashFn certs (.eq (.add a1 b1) (.add a2 b2))
  | ind_nat (v : Nat) (f : Form) (t : Term) :
      Derivable hashFn certs (substForm v .zero f) →
      Derivable hashFn certs (.imp f (substForm v (.succ (.var v)) f)) →
      Derivable hashFn certs (substForm v t f)
  | reflect_static_vm (r : Reflector) (expectedHash : Digest) (arg : Term) :
      (∀ env : Env, admitReflectStaticVM hashFn certs r expectedHash (evalTerm env arg)) →
      Derivable hashFn certs (.reflectPred r.reflId arg)

private theorem nat_induction_env (predSem : Nat → Nat → Prop) (v : Nat) (f : Form)
    (hBase : ∀ env : Env, holds predSem env (substForm v .zero f))
    (hStep : ∀ env : Env, holds predSem env f → holds predSem env (substForm v (.succ (.var v)) f))
    (env : Env) : ∀ n : Nat, holds predSem (envUpdate env v n) f := by
  intro n
  induction n with
  | zero =>
    have hb := (substForm_holds predSem env v .zero f).mp (hBase env)
    simpa [evalTerm] using hb
  | succ k ih =>
    have hs := hStep (envUpdate env v k) ih
    have hs' := (substForm_holds predSem (envUpdate env v k) v (.succ (.var v)) f).mp hs
    have hEqEnv : envUpdate (envUpdate env v k) v
        (evalTerm (envUpdate env v k) (.succ (.var v))) = envUpdate env v (k + 1) := by
      funext w
      unfold envUpdate
      by_cases hw : (w == v) = true
      · simp [hw, evalTerm]
      · simp [hw]
    rw [hEqEnv] at hs'
    exact hs'

theorem om_kernel_sound
    (hashFn : List UInt8 → Digest)
    (certs : List SoundnessRecord)
    (predSem : Nat → Nat → Prop)
    (hReg : CertRegistrySound hashFn certs predSem)
    {f : Form} (hDer : Derivable hashFn certs f) :
    ∀ env : Env, holds predSem env f := by
  induction hDer with
  | ax_k p q =>
    intro env hp _; exact hp
  | ax_s p q r =>
    intro env hpqr hpq hp; exact hpqr hp (hpq hp)
  | mp _ _ ihpq ihp =>
    intro env; exact ihpq env (ihp env)
  | subst v rep _ ih =>
    intro env
    exact (substForm_holds predSem env v rep _).mpr (ih (envUpdate env v (evalTerm env rep)))
  | eq_refl a =>
    intro env; rfl
  | eq_symm _ ih =>
    intro env; exact (ih env).symm
  | eq_trans _ _ ih1 ih2 =>
    intro env; exact (ih1 env).trans (ih2 env)
  | eq_cong_succ _ ih =>
    intro env
    have h := ih env
    simp only [holds] at h
    simp only [holds, evalTerm, h]
  | eq_cong_add _ _ ih1 ih2 =>
    intro env
    have h1 := ih1 env
    have h2 := ih2 env
    simp only [holds] at h1 h2
    simp only [holds, evalTerm, h1, h2]
  | ind_nat v f t _ _ ihBase ihStep =>
    intro env
    have hAll := nat_induction_env predSem v f ihBase ihStep env (evalTerm env t)
    exact (substForm_holds predSem env v t f).mpr hAll
  | reflect_static_vm r expectedHash arg hAdmit =>
    intro env
    exact reflect_hash_plus_soundness_cert_sound hashFn certs predSem hReg r expectedHash
      (evalTerm env arg) (hAdmit env)

#print axioms substTerm_eval
#print axioms substForm_holds
#print axioms reflect_hash_plus_soundness_cert_sound
#print axioms nat_induction_env
#print axioms om_kernel_sound

end OmegaImmortal.OmKernelLaw


/-
  An exact index for the judgments of the Wave 1 Lean calculus.
  The following statements concern Derivable as defined above. This
  calculus leaves the evaluator and resource functions as fields of
  a mathematical object. It imposes no fixed semantics for the bytes.
  No assertion about an executable evaluator follows from that choice.
-/
namespace OmegaImmortal.OmKernelLaw.Support

abbrev Label := List UInt8 → Digest
abbrev Books := List SoundnessRecord

def active (h : Label) (cs : Books) (i : Nat) : Prop :=
  ∃ c ∈ cs, c.kind = .soundnessCert ∧ c.verified = true ∧
    c.reflId = i ∧ ∃ bs, h bs = c.reflHash

def TotalOn (h : Label) (cs : Books) (P : Nat → Nat → Prop) : Prop :=
  ∀ i, active h cs i → ∀ x, P i x

def ValidFor (h : Label) (cs : Books) (P : Nat → Nat → Prop) : Prop :=
  ∀ f, Derivable h cs f → ∀ env, holds P env f

variable {h h' : Label} {cs ds : Books} {P : Nat → Nat → Prop} {i : Nat}

theorem has_index {r : Reflector} {a : Digest} {x : Nat}
    (ha : admitReflectStaticVM h cs r a x) : active h cs r.reflId := by
  obtain ⟨he, ⟨c, hc, hk, hh, hi, hv⟩, _, _⟩ := ha
  exact ⟨c, hc, hk, hv, hi, r.bytecode, he.trans hh.symm⟩

theorem all_terms (hi : active h cs i) (t : Term) :
    Derivable h cs (.reflectPred i t) := by
  obtain ⟨c, hc, hk, hv, hi, bs, he⟩ := hi
  let r : Reflector := ⟨i, bs, 1, 1, fun _ _ => some true, fun _ => 1⟩
  exact Derivable.reflect_static_vm r c.reflHash t
    (fun _ => ⟨he, ⟨c, hc, hk, rfl, hi, hv⟩, Nat.le_refl _, rfl⟩)

theorem total_to_registry (ht : TotalOn h cs P) :
    CertRegistrySound h cs P := by
  intro c hc hk hv r x he _ _ _
  exact ht c.reflId ⟨c, hc, hk, hv, rfl, r.bytecode, he⟩ x

theorem valid_to_total (hv : ValidFor h cs P) : TotalOn h cs P := by
  intro j hj x
  exact hv _ (all_terms hj (.var 0)) (fun _ => x)

theorem valid_iff_total : ValidFor h cs P ↔ TotalOn h cs P :=
  ⟨valid_to_total, fun ht _ hd => om_kernel_sound h cs P (total_to_registry ht) hd⟩

theorem registry_iff_total : CertRegistrySound h cs P ↔ TotalOn h cs P :=
  ⟨fun hreg => valid_to_total (fun _ hd => om_kernel_sound h cs P hreg hd), total_to_registry⟩

theorem exact_atom (t : Term) : Derivable h cs (.reflectPred i t) ↔ active h cs i := by
  refine ⟨fun hd => ?_, fun hi => all_terms hi t⟩
  have least : TotalOn h cs (fun j _ => active h cs j) := fun _ hj _ => hj
  exact (valid_iff_total.mpr least) _ hd (fun _ => 0)

theorem transport (incl : ∀ j, active h cs j → active h' ds j)
    {f : Form} (d : Derivable h cs f) : Derivable h' ds f := by
  induction d with
  | ax_k p q => exact .ax_k p q
  | ax_s p q r => exact .ax_s p q r
  | mp _ _ major minor => exact .mp major minor
  | subst v t _ ih => exact .subst v t ih
  | eq_refl a => exact .eq_refl a
  | eq_symm _ ih => exact .eq_symm ih
  | eq_trans _ _ hl hr => exact .eq_trans hl hr
  | eq_cong_succ _ ih => exact .eq_cong_succ ih
  | eq_cong_add _ _ hl hr => exact .eq_cong_add hl hr
  | ind_nat v f t _ _ h0 hs => exact .ind_nat v f t h0 hs
  | reflect_static_vm r a t ha =>
    exact all_terms (incl _ (has_index (ha (fun _ => 0)))) t

theorem order_embedding :
    (∀ f, Derivable h cs f → Derivable h' ds f) ↔
    (∀ j, active h cs j → active h' ds j) := by
  constructor
  · intro lift j hj
    exact (exact_atom .zero).mp (lift _ (all_terms hj .zero))
  · exact fun incl _ d => transport incl d

theorem same_theory :
    (∀ f, Derivable h cs f ↔ Derivable h' ds f) ↔
    (∀ j, active h cs j ↔ active h' ds j) := by
  constructor
  · intro eq j
    exact (exact_atom .zero).symm.trans ((eq _).trans (exact_atom .zero))
  · intro eq f
    exact ⟨transport (fun j => (eq j).mp), transport (fun j => (eq j).mpr)⟩

theorem small_separator (fails : ¬ ∀ f, Derivable h cs f → Derivable h' ds f) :
    ∃ j, Derivable h cs (.reflectPred j .zero) ∧
         ¬ Derivable h' ds (.reflectPred j .zero) := by
  refine Classical.byContradiction ?_
  intro same
  apply fails
  apply order_embedding.mpr
  intro j hj
  refine Classical.byContradiction ?_
  intro hn
  exact same ⟨j, all_terms hj .zero, fun d => hn ((exact_atom .zero).mp d)⟩

theorem union (j : Nat) :
    active h (cs ++ ds) j ↔ active h cs j ∨ active h ds j := by
  simp only [active, List.mem_append, or_and_right, exists_or]

theorem consistent_without_registry : ¬ Derivable h cs .bot := by
  have total : TotalOn h cs (fun _ _ => True) := fun _ _ _ => True.intro
  exact fun d => (valid_iff_total.mpr total) .bot d (fun _ => 0)


def tag (h : Label) (j : Nat) : SoundnessRecord :=
  ⟨.soundnessCert, h [], j, true⟩

theorem realized_by_map (h : Label) (js : List Nat) (j : Nat) :
    active h (js.map (tag h)) j ↔ j ∈ js := by
  constructor
  · rintro ⟨c, hc, _, _, hj, _⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    change k = j at hj
    exact hj ▸ hk
  · intro hj
    exact ⟨tag h j, List.mem_map.mpr ⟨j, hj, rfl⟩, rfl, rfl, rfl, [], rfl⟩

theorem finite_support (h : Label) (cs : Books) :
    ∃ js : List Nat, ∀ j, active h cs j ↔ j ∈ js := by
  classical
  let ids := cs.map SoundnessRecord.reflId
  refine ⟨ids.filter (fun j => decide (active h cs j)), ?_⟩
  intro j
  rw [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hj
    refine ⟨?_, hj⟩
    obtain ⟨c, hc, _, _, he, _⟩ := hj
    exact List.mem_map.mpr ⟨c, hc, he⟩
  · exact And.right

theorem normalize (h : Label) (cs : Books) (h' : Label) :
    ∃ js : List Nat, ∀ f, Derivable h cs f ↔ Derivable h' (js.map (tag h')) f := by
  obtain ⟨js, hj⟩ := finite_support h cs
  refine ⟨js, same_theory.mpr (fun j => (hj j).trans (realized_by_map h' js j).symm)⟩

-- A comparison at the atomic level with one fixed interpretation of the data.
def fixedAtom (h : Label) (cs : Books) (run : List UInt8 → Nat → Bool)
    (i x : Nat) : Prop :=
  ∃ c ∈ cs, c.kind = .soundnessCert ∧ c.verified = true ∧ c.reflId = i ∧
    ∃ bs, h bs = c.reflHash ∧ run bs x = true

theorem fixed_implies_active {run : List UInt8 → Nat → Bool} {x : Nat}
    (ha : fixedAtom h cs run i x) : active h cs i := by
  obtain ⟨c, hc, hk, hv, hi, bs, he, _⟩ := ha
  exact ⟨c, hc, hk, hv, hi, bs, he⟩

theorem neg_ctrl_unreachable_label :
    ¬ active (fun _ => []) [⟨.soundnessCert, [1], 0, true⟩] 0 := by
  rintro ⟨c, hc, _, _, _, bs, h⟩
  obtain rfl := List.mem_singleton.mp hc
  contradiction

theorem neg_ctrl_unverified (h : Label) :
    ¬ active h [⟨.soundnessCert, h [], 0, false⟩] 0 := by
  rintro ⟨c, hc, _, hv, _⟩
  obtain rfl := List.mem_singleton.mp hc
  contradiction

theorem neg_ctrl_kind (h : Label) :
    ¬ active h [⟨.refusalTuple, h [], 0, true⟩] 0 := by
  rintro ⟨c, hc, hk, _⟩
  obtain rfl := List.mem_singleton.mp hc
  contradiction

theorem neg_ctrl_nonconstant (h : Label) :
    ¬ CertRegistrySound h [tag h 0] (fun _ x => x = 0) := by
  intro hv
  have ha : active h [tag h 0] 0 := ⟨tag h 0, by simp, rfl, rfl, rfl, [], rfl⟩
  exact Nat.one_ne_zero (registry_iff_total.mp hv 0 ha 1)

theorem neg_ctrl_fixed_interpretation (h : Label) (x : Nat) :
    fixedAtom h [tag h 0] (fun _ n => decide (n = 0)) 0 x ↔ x = 0 := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hx⟩
    exact of_decide_eq_true hx
  · rintro rfl
    exact ⟨tag h 0, by simp, rfl, rfl, rfl, [], rfl, rfl⟩

#print axioms has_index
#print axioms all_terms
#print axioms total_to_registry
#print axioms valid_to_total
#print axioms valid_iff_total
#print axioms registry_iff_total
#print axioms exact_atom
#print axioms transport
#print axioms order_embedding
#print axioms same_theory
#print axioms small_separator
#print axioms union
#print axioms consistent_without_registry
#print axioms realized_by_map
#print axioms finite_support
#print axioms normalize
#print axioms fixed_implies_active
#print axioms neg_ctrl_unreachable_label
#print axioms neg_ctrl_unverified
#print axioms neg_ctrl_kind
#print axioms neg_ctrl_nonconstant
#print axioms neg_ctrl_fixed_interpretation

end OmegaImmortal.OmKernelLaw.Support


/-
  Comparison calculus for the fixed test. The logical constructors
  below reproduce the Wave 1 constructors. Reflection uses one
  eligible byte string for every environment of the chosen argument.
  The test models the whole acceptance decision. This is an abstract
  mathematical comparison, independent of any evaluator implementation.
-/
namespace OmegaImmortal.OmKernelLaw.Support.RigidModel

abbrev Test := List UInt8 → Nat → Bool

def enabled (h : Label) (cs : Books) (i : Nat) (bs : List UInt8) : Prop :=
  ∃ c ∈ cs, c.kind = .soundnessCert ∧ c.verified = true ∧
    c.reflId = i ∧ h bs = c.reflHash

inductive Rigid
    (h : Label) (cs : Books) (run : Test) : Form → Prop where
  | ax_k (p q : Form) :
      Rigid h cs run (.imp p (.imp q p))
  | ax_s (p q r : Form) :
      Rigid h cs run (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | mp {p q : Form} :
      Rigid h cs run (.imp p q) →
      Rigid h cs run p →
      Rigid h cs run q
  | subst (v : Nat) (rep : Term) {f : Form} :
      Rigid h cs run f →
      Rigid h cs run (substForm v rep f)
  | eq_refl (a : Term) :
      Rigid h cs run (.eq a a)
  | eq_symm {a b : Term} :
      Rigid h cs run (.eq a b) →
      Rigid h cs run (.eq b a)
  | eq_trans {a b c : Term} :
      Rigid h cs run (.eq a b) →
      Rigid h cs run (.eq b c) →
      Rigid h cs run (.eq a c)
  | eq_cong_succ {a b : Term} :
      Rigid h cs run (.eq a b) →
      Rigid h cs run (.eq (.succ a) (.succ b))
  | eq_cong_add {a1 a2 b1 b2 : Term} :
      Rigid h cs run (.eq a1 a2) →
      Rigid h cs run (.eq b1 b2) →
      Rigid h cs run (.eq (.add a1 b1) (.add a2 b2))
  | ind_nat (v : Nat) (f : Form) (t : Term) :
      Rigid h cs run (substForm v .zero f) →
      Rigid h cs run (.imp f (substForm v (.succ (.var v)) f)) →
      Rigid h cs run (substForm v t f)
  | reflect (i : Nat) (bs : List UInt8) (arg : Term)
      (en : enabled h cs i bs)
      (accept : ∀ e : Env, run bs (evalTerm e arg) = true) :
      Rigid h cs run (.reflectPred i arg)

variable {h : Label} {cs : Books} {run : Test} {f : Form} {i x : Nat}

def Covers (h : Label) (cs : Books) (run : Test) (n : Nat)
    (P : Nat → Nat → Prop) : Prop :=
  ∀ j bs, enabled h cs j bs → bs.length < n → ∀ y, run bs y = true → P j y

def Uses (h : Label) (cs : Books) (run : Test) (ws : List (List UInt8))
    (P : Nat → Nat → Prop) : Prop :=
  ∀ j bs, enabled h cs j bs → bs ∈ ws → ∀ y, run bs y = true → P j y

theorem shrink {m n : List (List UInt8)} {P : Nat → Nat → Prop}
    (hc : Uses h cs run n P) (hm : ∀ b, b ∈ m → b ∈ n) : Uses h cs run m P :=
  fun j bs he hb => hc j bs he (hm bs hb)

/-- Each proof uses a finite list of strings, independent of the environment. -/
theorem finite_uses (d : Rigid h cs run f) :
    ∃ ws, ∀ P, Uses h cs run ws P → ∀ e, holds P e f := by
  induction d with
  | ax_k p q => exact ⟨[], fun _ _ _ hp _ => hp⟩
  | ax_s p q r => exact ⟨[], fun _ _ _ hpqr hpq hp => hpqr hp (hpq hp)⟩
  | mp _ _ ha hb =>
    obtain ⟨a, h1⟩ := ha
    obtain ⟨b, h2⟩ := hb
    exact ⟨a ++ b, fun P hc e =>
      h1 P (shrink hc (fun _ hi => List.mem_append_left b hi)) e
        (h2 P (shrink hc (fun _ hi => List.mem_append_right a hi)) e)⟩
  | subst v rep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun P hc e =>
      (substForm_holds P e v rep _).mpr (hn P hc (envUpdate e v (evalTerm e rep)))⟩
  | eq_refl a => exact ⟨[], fun _ _ _ => rfl⟩
  | eq_symm _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun P hc e => (hn P hc e).symm⟩
  | eq_trans _ _ hl hr =>
    obtain ⟨a, h1⟩ := hl
    obtain ⟨b, h2⟩ := hr
    exact ⟨a ++ b, fun P hc e =>
      (h1 P (shrink hc (fun _ hi => List.mem_append_left b hi)) e).trans
      (h2 P (shrink hc (fun _ hi => List.mem_append_right a hi)) e)⟩
  | eq_cong_succ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun P hc e => congrArg Nat.succ (hn P hc e)⟩
  | eq_cong_add _ _ hl hr =>
    obtain ⟨a, h1⟩ := hl
    obtain ⟨b, h2⟩ := hr
    refine ⟨a ++ b, ?_⟩
    intro P hc e
    have hL := h1 P (shrink hc (fun _ hi => List.mem_append_left b hi)) e
    have hR := h2 P (shrink hc (fun _ hi => List.mem_append_right a hi)) e
    simp only [holds] at hL hR
    simp only [holds, evalTerm, hL, hR]
  | ind_nat v f t _ _ hb hs =>
    obtain ⟨a, h1⟩ := hb
    obtain ⟨b, h2⟩ := hs
    refine ⟨a ++ b, ?_⟩
    intro P hc e
    exact (substForm_holds P e v t f).mpr
      (nat_induction_env P v f
        (h1 P (shrink hc (fun _ hi => List.mem_append_left b hi)))
        (h2 P (shrink hc (fun _ hi => List.mem_append_right a hi))) e (evalTerm e t))
  | reflect j bs t he ha =>
    exact ⟨[bs], fun _ hc e => hc j bs he (by simp) _ (ha e)⟩

theorem atom_finite (t : Term) (d : Rigid h cs run (.reflectPred i t)) :
    ∃ ws : List (List UInt8), ∀ e, ∃ bs, enabled h cs i bs ∧ bs ∈ ws ∧
      run bs (evalTerm e t) = true := by
  obtain ⟨ws, hw⟩ := finite_uses d
  exact ⟨ws, hw (fun j y => ∃ bs, enabled h cs j bs ∧ bs ∈ ws ∧ run bs y = true)
    (fun _ bs he hb _ ha => ⟨bs, he, hb, ha⟩)⟩

theorem list_bound (ws : List (List UInt8)) :
    ∃ n, ∀ bs ∈ ws, List.length bs < n := by
  induction ws with
  | nil => exact ⟨0, fun _ hb => by cases hb⟩
  | cons b ws ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (b.length + 1) n, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (hn _ hmem) (Nat.le_max_right _ _)

theorem compact (d : Rigid h cs run f) :
    ∃ n, ∀ P, Covers h cs run n P → ∀ e, holds P e f := by
  obtain ⟨ws, hws⟩ := finite_uses d
  obtain ⟨n, hn⟩ := list_bound ws
  exact ⟨n, fun P hc => hws P (fun j bs he hb => hc j bs he (hn bs hb))⟩

theorem atom_cover (t : Term) (d : Rigid h cs run (.reflectPred i t)) :
    ∃ n, ∀ e, ∃ bs, enabled h cs i bs ∧ bs.length < n ∧
      run bs (evalTerm e t) = true := by
  obtain ⟨n, hn⟩ := compact d
  exact ⟨n, hn (fun j y => ∃ bs, enabled h cs j bs ∧ bs.length < n ∧ run bs y = true)
    (fun _ bs he hb _ ha => ⟨bs, he, hb, ha⟩)⟩

def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

theorem eval_numeral (e : Env) (n : Nat) : evalTerm e (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem ground :
    Rigid h cs run (.reflectPred i (numeral x)) ↔ fixedAtom h cs run i x := by
  constructor
  · intro d
    obtain ⟨_, hn⟩ := atom_cover _ d
    obtain ⟨bs, ⟨c, hc, hk, hv, hi, he⟩, _, ha⟩ := hn (fun _ => 0)
    rw [eval_numeral] at ha
    exact ⟨c, hc, hk, hv, hi, bs, he, ha⟩
  · rintro ⟨c, hc, hk, hv, hi, bs, he, ha⟩
    exact .reflect i bs _ ⟨c, hc, hk, hv, hi, he⟩ (fun e => by rw [eval_numeral]; exact ha)

theorem compatible (P : Nat → Nat → Prop) :
    (∀ g, Rigid h cs run g → ∀ e, holds P e g) ↔
      (∀ j y, fixedAtom h cs run j y → P j y) := by
  constructor
  · intro valid j y ha
    have hy := valid _ (ground.mpr ha) (fun _ => 0)
    simp only [holds, eval_numeral] at hy
    exact hy
  · intro covers g d
    obtain ⟨_, hn⟩ := compact d
    refine hn P ?_
    rintro j bs ⟨c, hc, hk, hv, hi, he⟩ _ y ha
    exact covers j y ⟨c, hc, hk, hv, hi, bs, he, ha⟩

def always : Test := fun _ _ => true

theorem forget (d : Rigid h cs run f) : Derivable h cs f := by
  induction d with
  | ax_k p q => exact .ax_k p q
  | ax_s p q r => exact .ax_s p q r
  | mp _ _ major minor => exact .mp major minor
  | subst v t _ ih => exact .subst v t ih
  | eq_refl a => exact .eq_refl a
  | eq_symm _ ih => exact .eq_symm ih
  | eq_trans _ _ hl hr => exact .eq_trans hl hr
  | eq_cong_succ _ ih => exact .eq_cong_succ ih
  | eq_cong_add _ _ hl hr => exact .eq_cong_add hl hr
  | ind_nat v f t _ _ h0 hs => exact .ind_nat v f t h0 hs
  | reflect j bs t he _ =>
    obtain ⟨c, hc, hk, hv, hi, he'⟩ := he
    exact all_terms ⟨c, hc, hk, hv, hi, bs, he'⟩ t

theorem embed (d : Derivable h cs f) : Rigid h cs always f := by
  induction d with
  | ax_k p q => exact .ax_k p q
  | ax_s p q r => exact .ax_s p q r
  | mp _ _ major minor => exact .mp major minor
  | subst v t _ ih => exact .subst v t ih
  | eq_refl a => exact .eq_refl a
  | eq_symm _ ih => exact .eq_symm ih
  | eq_trans _ _ hl hr => exact .eq_trans hl hr
  | eq_cong_succ _ ih => exact .eq_cong_succ ih
  | eq_cong_add _ _ hl hr => exact .eq_cong_add hl hr
  | ind_nat v f t _ _ h0 hs => exact .ind_nat v f t h0 hs
  | reflect_static_vm r a t ha =>
    obtain ⟨c, hc, hk, hv, hi, bs, he⟩ := has_index (ha (fun _ => 0))
    exact .reflect r.reflId bs t ⟨c, hc, hk, hv, hi, he⟩ (fun _ => rfl)

theorem top_iff : Rigid h cs always f ↔ Derivable h cs f := ⟨forget, embed⟩

/-- One active ID, all strings eligible. A string accepts the initial
    segment ending at its length. -/
def oneLabel : Label := fun _ => []
def book : Books := [tag oneLabel 0]
def prefixTest : Test := fun bs n => decide (n ≤ bs.length)

theorem eligible (bs : List UInt8) : enabled oneLabel book 0 bs :=
  ⟨tag oneLabel 0, by simp [book], rfl, rfl, rfl, rfl⟩

theorem common_prefix (m : Nat) :
    ∃ bs, enabled oneLabel book 0 bs ∧ ∀ y ≤ m, prefixTest bs y = true := by
  refine ⟨List.replicate m 0, eligible _, ?_⟩
  intro y hy
  simpa [prefixTest] using hy

theorem all_points (j y : Nat) :
    fixedAtom oneLabel book prefixTest j y ↔ fixedAtom oneLabel book always j y := by
  constructor
  · rintro ⟨c, hc, hk, hv, hi, bs, he, _⟩
    exact ⟨c, hc, hk, hv, hi, bs, he, rfl⟩
  · rintro ⟨c, hc, _, _, hi, _⟩
    have eqc : c = tag oneLabel 0 := List.mem_singleton.mp hc
    subst c
    change 0 = j at hi
    subst j
    obtain ⟨bs, ⟨c, hc, hk, hv, hi, he⟩, ha⟩ := common_prefix y
    exact ⟨c, hc, hk, hv, hi, bs, he, ha y (Nat.le_refl _)⟩

theorem same_numerals (j y : Nat) :
    Rigid oneLabel book prefixTest (.reflectPred j (numeral y)) ↔
      Rigid oneLabel book always (.reflectPred j (numeral y)) :=
  ground.trans ((all_points j y).trans ground.symm)

theorem same_models (P : Nat → Nat → Prop) :
    (∀ g, Rigid oneLabel book prefixTest g → ∀ e, holds P e g) ↔
    (∀ g, Rigid oneLabel book always g → ∀ e, holds P e g) := by
  rw [compatible, compatible]
  exact ⟨fun v j y h => v j y ((all_points j y).mpr h),
         fun v j y h => v j y ((all_points j y).mp h)⟩

theorem neg_ctrl_infinite_extension :
    ¬ Rigid oneLabel book prefixTest (.reflectPred 0 (.var 0)) := by
  intro d
  obtain ⟨n, hn⟩ := atom_cover _ d
  obtain ⟨bs, _, hlt, ha⟩ := hn (fun _ => n)
  have hle : n ≤ bs.length := of_decide_eq_true ha
  exact (Nat.not_le.mpr hlt) hle

theorem strict :
    (∀ g, Rigid oneLabel book prefixTest g → Rigid oneLabel book always g) ∧
    (Rigid oneLabel book always (.reflectPred 0 (.var 0)) ∧
      ¬ Rigid oneLabel book prefixTest (.reflectPred 0 (.var 0))) :=
  ⟨fun _ d => embed (forget d), .reflect 0 [] _ (eligible []) (fun _ => rfl),
   neg_ctrl_infinite_extension⟩

def closed : Term → Prop
  | .var _ => False
  | .zero => True
  | .succ t => closed t
  | .add a b => closed a ∧ closed b

theorem no_variables {t : Term} (hc : closed t) (e e' : Env) :
    evalTerm e t = evalTerm e' t := by
  induction t with
  | var _ => exact False.elim hc
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ (ih hc)
  | add a b ha hb =>
    simp only [closed] at hc
    simp only [evalTerm, ha hc.1, hb hc.2]

theorem open_large {t : Term} (ho : ¬ closed t) (n : Nat) :
    n ≤ evalTerm (fun _ => n) t := by
  induction t with
  | var _ => exact Nat.le_refl n
  | zero => exact False.elim (ho True.intro)
  | succ _ ih => exact Nat.le.step (ih ho)
  | add a b ha hb =>
    by_cases h : closed a
    · have h' : ¬ closed b := fun k => ho ⟨h, k⟩
      exact Nat.le_trans (hb h') (Nat.le_add_left _ _)
    · exact Nat.le_trans (ha h) (Nat.le_add_right _ _)

/-- No use of implication, substitution, equality or induction can
    produce an additional open atomic theorem in this model. -/
theorem prefix_exact (t : Term) :
    Rigid oneLabel book prefixTest (.reflectPred 0 t) ↔ closed t := by
  constructor
  · intro d
    obtain ⟨n, hn⟩ := atom_cover t d
    obtain ⟨bs, _, hlt, ha⟩ := hn (fun _ => n)
    have hle : evalTerm (fun _ => n) t ≤ bs.length := of_decide_eq_true ha
    exact Classical.byContradiction fun h =>
      (Nat.not_le.mpr hlt) (Nat.le_trans (open_large h n) hle)
  · intro hc
    obtain ⟨bs, he, ha⟩ := common_prefix (evalTerm (fun _ => 0) t)
    exact .reflect 0 bs t he fun e => ha _ (Nat.le_of_eq (no_variables hc e _))

theorem neg_ctrl_open_sum (t : Term) (v : Nat) :
    ¬ Rigid oneLabel book prefixTest (.reflectPred 0 (.add t (.var v))) := by
  intro d
  have hh := (prefix_exact _).mp d
  simp only [closed] at hh
  exact hh.2

/-- A directed family lets one eligible string cover two acceptance sets. -/
def DirectedAt (h : Label) (cs : Books) (run : Test) (i : Nat) : Prop :=
  ∀ a b, enabled h cs i a → enabled h cs i b →
    ∃ c, enabled h cs i c ∧
      ∀ n, run a n = true ∨ run b n = true → run c n = true

def Uniform (h : Label) (cs : Books) (run : Test) (i : Nat) (t : Term) : Prop :=
  ∃ b, enabled h cs i b ∧ ∀ e, run b (evalTerm e t) = true

theorem merge_list (hd : DirectedAt h cs run i) {b : List UInt8}
    (hb : enabled h cs i b) (ws : List (List UInt8)) :
    ∃ c, enabled h cs i c ∧
      ∀ a ∈ ws, enabled h cs i a → ∀ n, run a n = true → run c n = true := by
  induction ws with
  | nil => exact ⟨b, hb, fun _ ha => by cases ha⟩
  | cons a ws ih =>
    obtain ⟨c, hc, hcov⟩ := ih
    by_cases he : enabled h cs i a
    · obtain ⟨u, hu, hmerge⟩ := hd a c he hc
      refine ⟨u, hu, ?_⟩
      intro z hz hen n hn
      rcases List.mem_cons.mp hz with rfl | hm
      · exact hmerge n (.inl hn)
      · exact hmerge n (.inr (hcov z hm hen n hn))
    · refine ⟨c, hc, ?_⟩
      intro z hz hen
      rcases List.mem_cons.mp hz with rfl | hm
      · exact (he hen).elim
      · exact hcov z hm hen

theorem uniform_intro (t : Term) (hu : Uniform h cs run i t) :
    Rigid h cs run (.reflectPred i t) := by
  obtain ⟨b, he, ha⟩ := hu
  exact .reflect i b t he ha

theorem uniform_iff (hd : DirectedAt h cs run i) (t : Term) :
    Rigid h cs run (.reflectPred i t) ↔ Uniform h cs run i t := by
  refine ⟨?_, uniform_intro t⟩
  intro d
  obtain ⟨ws, hw⟩ := atom_finite t d
  obtain ⟨b, he, _, _⟩ := hw (fun _ => 0)
  obtain ⟨c, hc, hcov⟩ := merge_list hd he ws
  refine ⟨c, hc, ?_⟩
  intro e
  obtain ⟨a, hen, hm, ha⟩ := hw e
  exact hcov a hm hen _ ha

variable {h' : Label} {ds : Books} {test : Test}

theorem rigid_transport
    (incl : ∀ j t, Uniform h cs run j t → Rigid h' ds test (.reflectPred j t))
    (d : Rigid h cs run f) : Rigid h' ds test f := by
  induction d with
  | ax_k p q => exact .ax_k p q
  | ax_s p q r => exact .ax_s p q r
  | mp _ _ major minor => exact .mp major minor
  | subst v t _ ih => exact .subst v t ih
  | eq_refl a => exact .eq_refl a
  | eq_symm _ ih => exact .eq_symm ih
  | eq_trans _ _ hl hr => exact .eq_trans hl hr
  | eq_cong_succ _ ih => exact .eq_cong_succ ih
  | eq_cong_add _ _ hl hr => exact .eq_cong_add hl hr
  | ind_nat v f t _ _ h0 hs => exact .ind_nat v f t h0 hs
  | reflect j bs t he ha => exact incl j t ⟨bs, he, ha⟩

theorem rigid_order (hd : ∀ j, DirectedAt h' ds test j) :
    (∀ g, Rigid h cs run g → Rigid h' ds test g) ↔
    (∀ j t, Uniform h cs run j t → Uniform h' ds test j t) :=
  ⟨fun inc j t hu => (uniform_iff (hd j) t).mp (inc _ (uniform_intro t hu)),
   fun inc _ => rigid_transport (fun j t hu => uniform_intro t (inc j t hu))⟩

theorem prefix_directed (h : Label) (cs : Books) (j : Nat) :
    DirectedAt h cs prefixTest j := by
  intro a b ha hb
  rcases Nat.le_total a.length b.length with hab | hba
  · refine ⟨b, hb, ?_⟩
    intro n hn
    rcases hn with h1 | h2
    · exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) hab)
    · exact h2
  · refine ⟨a, ha, ?_⟩
    intro n hn
    rcases hn with h1 | h2
    · exact h1
    · exact decide_eq_true (Nat.le_trans (of_decide_eq_true h2) hba)

/-- With two incomparable acceptance sets, induction can go beyond a direct leaf. -/
def splitTest (bs : List UInt8) (n : Nat) : Bool :=
  match bs with
  | [] => decide (n = 0)
  | _ :: _ => decide (0 < n)

theorem split_derived : Rigid oneLabel book splitTest (.reflectPred 0 (.var 0)) := by
  have hz : Rigid oneLabel book splitTest (.reflectPred 0 .zero) :=
    .reflect 0 [] .zero (eligible []) (fun _ => rfl)
  have hs : Rigid oneLabel book splitTest (.reflectPred 0 (.succ (.var 0))) :=
    .reflect 0 [0] _ (eligible _) (fun _ => rfl)
  have step : Rigid oneLabel book splitTest
      (.imp (.reflectPred 0 (.var 0)) (.reflectPred 0 (.succ (.var 0)))) :=
    .mp (.ax_k _ _) hs
  exact .ind_nat 0 (.reflectPred 0 (.var 0)) (.var 0) hz step

theorem neg_ctrl_drop_direction :
    ¬ Uniform oneLabel book splitTest 0 (.var 0) := by
  rintro ⟨b, _, hb⟩
  cases b with
  | nil => exact Bool.false_ne_true (hb (fun _ => 1))
  | cons _ _ => exact Bool.false_ne_true (hb (fun _ => 0))

theorem split_not_directed : ¬ DirectedAt oneLabel book splitTest 0 := by
  intro hd
  exact neg_ctrl_drop_direction ((uniform_iff hd _).mp split_derived)

#print axioms finite_uses
#print axioms atom_finite
#print axioms list_bound
#print axioms merge_list
#print axioms uniform_intro
#print axioms uniform_iff
#print axioms rigid_transport
#print axioms rigid_order
#print axioms prefix_directed
#print axioms split_derived
#print axioms neg_ctrl_drop_direction
#print axioms split_not_directed
#print axioms shrink
#print axioms compact
#print axioms atom_cover
#print axioms eval_numeral
#print axioms ground
#print axioms compatible
#print axioms forget
#print axioms embed
#print axioms top_iff
#print axioms eligible
#print axioms common_prefix
#print axioms all_points
#print axioms same_numerals
#print axioms same_models
#print axioms neg_ctrl_infinite_extension
#print axioms strict
#print axioms no_variables
#print axioms open_large
#print axioms prefix_exact
#print axioms neg_ctrl_open_sum

end OmegaImmortal.OmKernelLaw.Support.RigidModel
