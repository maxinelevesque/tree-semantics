/-
# Presentation-relative internal identity proofs for finite ground theories

Operations are actual internal natural endomaps applied to fixed-arity
Cantor tuples. The validity guard contains exactly the finitely many term
axioms of the given presentation. Every term-equality rule constructs an
identity proof with lambda, reflexivity and J; model truth is never used.
The schema covers arbitrary operation arities and actual GAT derivations,
including conversion and argument congruence, whenever term axioms contain
no variables. Its finite algebraic presentation constructor is independent
of the earlier fixed monoid presentation.

Not proved here. A single internal induction over arbitrary numeric
presentation/derivation codes, open axiom schemas, dependent model carriers,
or a resource bound for evaluating the internal model. These are
proof-producing schemas, not a uniform internal reflection principle.
-/
import TreeCalculus.GatSelfAcceptWordAllLogic
import TreeCalculus.GatSelfAcceptFragLogic
import TreeCalculus.GatInternalSound15Codec

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The carrier of the explicitly constructed algebraic presentations. -/
def r15SoundSort : Srt := ⟨0, []⟩

/-- Finite signatures of arbitrary arity and finite equations, using original
GAT operation indices (index zero is the carrier declaration). -/
def r15SoundPres (arities : List Nat) (equations : List (Tm × Tm)) : Pres :=
  [.sort []] ++ arities.map (fun n => .op (List.replicate n r15SoundSort) r15SoundSort) ++
    equations.map (fun e => .ax [] e.1 e.2 r15SoundSort)

/-- A decidable syntax condition, not an assumption of semantic soundness. -/
def r15SoundGround (P : Pres) : Bool := P.all fun D => match D with
  | .ax _ l r _ => l.scoped 0 && r.scoped 0
  | _ => true

theorem r15SoundGround_ax {P : Pres} (hP : r15SoundGround P = true)
    {k : Nat} {Δ : Ctx} {l r : Tm} {A : Srt} (hk : P[k]? = some (.ax Δ l r A)) :
    l.scoped 0 = true ∧ r.scoped 0 = true := by
  have h := List.all_eq_true.1 hP _ (List.mem_of_getElem? hk)
  simpa only [Bool.and_eq_true] using h

mutual
theorem r15SoundGround_subst (σ : List Tm) : ∀ t : Tm,
    t.scoped 0 = true → t.subst σ = t
  | .var i, h => by simp [Tm.scoped] at h
  | .op f ts, h => by
    exact congrArg (Tm.op f) (r15SoundGround_substL σ ts h)
theorem r15SoundGround_substL (σ : List Tm) : ∀ ts : List Tm,
    Tm.scopedL 0 ts = true → Tm.substL σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [Tm.substL, r15SoundGround_subst σ t h.1, r15SoundGround_substL σ ts h.2]
end

/-- Actual internal constant functions also totalize finite model tables. -/
def r15SoundConst (g : Tm) (k : Nat) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) (giNum (giNE g) k)

theorem r15SoundConst_typed {g : Tm} (hg : GinT g Con) (k : Nat) :
    GinT (r15SoundConst g k) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (ginT_num (ginT_NE hg) k)

def r15SoundTable (g : Tm) (fs : List Tm) (f : Nat) : Tm := fs.getD f (r15SoundConst g 0)

theorem r15SoundTable_typed {g : Tm} (hg : GinT g Con) (fs : List Tm)
    (hfs : ∀ f ∈ fs, GinT f (TmS g (gskNN g))) (i : Nat) :
    GinT (r15SoundTable g fs i) (TmS g (gskNN g)) := by
  unfold r15SoundTable
  rw [List.getD_eq_getElem?_getD]
  cases h : fs[i]? with
  | none => exact r15SoundConst_typed hg 0
  | some f => exact hfs f (List.mem_of_getElem? h)

/-- The actual finite model-program codec uses the existing term codec. -/
def r15SoundModelCode (fs : List Tm) : Nat := ginCodeList ginCodeTm fs

theorem r15SoundModelCode_injective (fs gs : List Tm)
    (h : r15SoundModelCode fs = r15SoundModelCode gs) : fs = gs :=
  ginCodeList_inj ginCodeTm_inj fs gs h

/- Fixed-arity tuples use nested Cantor pairing with terminal zero. The
arity comes from the checked signature; this is not a variable-length codec. -/
mutual
def r15SoundEval (g : Tm) (M env : Nat → Tm) : Tm → Tm
  | .var i => env i
  | .op f ts => gskApN g (M f) (r15SoundEvalL g M env ts)
def r15SoundEvalL (g : Tm) (M env : Nat → Tm) : List Tm → Tm
  | [] => giNum g 0
  | t :: ts => gskPairI g (r15SoundEval g M env t) (r15SoundEvalL g M env ts)
end

mutual
theorem r15SoundEval_typed {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) :
    ∀ t, GinT (r15SoundEval g M env t) (TmS g (giNatTy g))
  | .var i => he i
  | .op f ts => gskT_apN hg (hM f) (r15SoundEvalL_typed hg M env hM he ts)
theorem r15SoundEvalL_typed {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) :
    ∀ ts, GinT (r15SoundEvalL g M env ts) (TmS g (giNatTy g))
  | [] => ginT_num hg 0
  | t :: ts => gskT_pair hg (r15SoundEval_typed hg M env hM he t)
      (r15SoundEvalL_typed hg M env hM he ts)
end

/-- Reindex every actual model program, preserving the same finite data. -/
def r15SoundSubM (g d s : Tm) (M : Nat → Tm) : Nat → Tm := fun f => gsa14NSub g d s (M f)
def r15SoundSubEnv (g d s : Tm) (env : Nat → Tm) : Nat → Tm := fun i => gsa14SN g d s (env i)

mutual
theorem r15SoundEval_sub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS d (gskNN d)))
    (he : ∀ i, GinT (env i) (TmS d (giNatTy d))) : ∀ t,
    GinE (gsa14SN g d s (r15SoundEval d M env t))
      (r15SoundEval g (r15SoundSubM g d s M) (r15SoundSubEnv g d s env) t)
      (TmS g (giNatTy g))
  | .var i => .refl (gslT_subN hg hd hs (he i))
  | .op f ts =>
    (gsa14NAplSub hg hd hs (hM f) (r15SoundEvalL_typed hd M env hM he ts)).trans
      (gsa14NAplCong hg (.refl (gsa14NSubT hg hd hs (hM f)))
        (r15SoundEvalL_sub hg hd hs M env hM he ts)
        (gslT_subN hg hd hs (r15SoundEvalL_typed hd M env hM he ts)))
theorem r15SoundEvalL_sub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS d (gskNN d)))
    (he : ∀ i, GinT (env i) (TmS d (giNatTy d))) : ∀ ts,
    GinE (gsa14SN g d s (r15SoundEvalL d M env ts))
      (r15SoundEvalL g (r15SoundSubM g d s M) (r15SoundSubEnv g d s env) ts)
      (TmS g (giNatTy g))
  | [] => ginNumSub hg hd hs 0
  | t :: ts => gsa14OPair hg hd hs (r15SoundEval_typed hd M env hM he t)
      (r15SoundEvalL_typed hd M env hM he ts)
      (r15SoundEval_sub hg hd hs M env hM he t) (r15SoundEvalL_sub hg hd hs M env hM he ts)
end

/-- Only declared term axioms enter the validity premise. -/
def r15SoundAxiomGuard (g : Tm) (M env : Nat → Tm) : Decl → Tm
  | .ax _ l r _ => ginEqI g (r15SoundEval g M env l) (r15SoundEval g M env r)
  | _ => ginTt g

def r15SoundValid (g : Tm) (M env : Nat → Tm) (P : Pres) : Tm :=
  gsa14FragAnds (gskAlgT g) (P.map (r15SoundAxiomGuard g M env))

theorem r15SoundAxiomGuard_typed {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (D : Decl) :
    GinT (r15SoundAxiomGuard g M env D) (TmS g (ginBo g)) := by
  cases D with
  | ax Δ l r A =>
    exact ginT_eq hg (r15SoundEval_typed hg M env hM he l)
      (r15SoundEval_typed hg M env hM he r)
  | _ => exact ginT_true hg

theorem r15SoundValid_typed {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (P : Pres) :
    GinT (r15SoundValid g M env P) (TmS g (ginBo g)) := by
  apply gsa14FragAnds_typed hg
  intro b hb
  obtain ⟨D, _, rfl⟩ := List.mem_map.1 hb
  exact r15SoundAxiomGuard_typed hg M env hM he D

/-- The conjunction itself is natural under arbitrary actual substitutions. -/
theorem r15SoundAnds_sub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (bs : List Tm)
    (hbs : ∀ b ∈ bs, GinT b (TmS d (ginBo d))) :
    GinE (gsa14SB g d s (gsa14FragAnds (gskAlgT d) bs))
      (gsa14FragAnds (gskAlgT g) (bs.map (gsa14SB g d s))) (TmS g (ginBo g)) := by
  induction bs with
  | nil =>
    exact (gslEqSub hg hd hs (ginT_num hd 0) (ginT_num hd 0)).trans
      (gslCongEq hg (gslT_subN hg hd hs (ginT_num hd 0)) (gslT_subN hg hd hs (ginT_num hd 0))
        (ginNumSub hg hd hs 0) (ginNumSub hg hd hs 0))
  | cons b bs ih =>
    have hb := hbs b (by simp)
    have ht := gsa14FragAnds_typed hd bs (fun c hc => hbs c (by simp [hc]))
    exact (gsa14And_sub hg hd hs hb ht).trans
      (gslCongIf hg (ih (fun c hc => hbs c (by simp [hc]))) (.refl (ginT_false hg))
        (.refl (gslT_subB hg hd hs hb)) (gslT_subB hg hd hs hb))

theorem r15SoundValid_sub {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS d (gskNN d)))
    (he : ∀ i, GinT (env i) (TmS d (giNatTy d))) (P : Pres) :
    GinE (gsa14SB g d s (r15SoundValid d M env P))
      (r15SoundValid g (r15SoundSubM g d s M) (r15SoundSubEnv g d s env) P)
      (TmS g (ginBo g)) := by
  induction P with
  | nil =>
    exact (gslEqSub hg hd hs (ginT_num hd 0) (ginT_num hd 0)).trans
      (gslCongEq hg (gslT_subN hg hd hs (ginT_num hd 0)) (gslT_subN hg hd hs (ginT_num hd 0))
        (ginNumSub hg hd hs 0) (ginNumSub hg hd hs 0))
  | cons D P ih =>
    have hD := r15SoundAxiomGuard_typed hd M env hM he D
    have hP := r15SoundValid_typed hd M env hM he P
    have eD : GinE (gsa14SB g d s (r15SoundAxiomGuard d M env D))
        (r15SoundAxiomGuard g (r15SoundSubM g d s M) (r15SoundSubEnv g d s env) D)
        (TmS g (ginBo g)) := by
      cases D with
      | ax Δ l r A =>
        exact (gslEqSub hg hd hs (r15SoundEval_typed hd M env hM he l)
          (r15SoundEval_typed hd M env hM he r)).trans
          (gslCongEq hg (gslT_subN hg hd hs (r15SoundEval_typed hd M env hM he l))
            (gslT_subN hg hd hs (r15SoundEval_typed hd M env hM he r))
            (r15SoundEval_sub hg hd hs M env hM he l)
            (r15SoundEval_sub hg hd hs M env hM he r))
      | _ => exact gseTrueSub hg hd hs
    exact (gsa14And_sub hg hd hs hD hP).trans
      (gslCongIf hg ih (.refl (ginT_false hg)) eD (gslT_subB hg hd hs hD))

/-- Select the declared axiom's actual identity proof from the finite guard. -/
def r15SoundValidAx {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (P : Pres)
    (p : gsa14BoolProof g (r15SoundValid g M env P))
    {k : Nat} {Δ : Ctx} {l r : Tm} {A : Srt} (hk : P[k]? = some (.ax Δ l r A)) :
    gsa14NatEq g (r15SoundEval g M env l) (r15SoundEval g M env r) := by
  have hbs : ∀ b ∈ P.map (r15SoundAxiomGuard g M env), GinT b (TmS g (ginBo g)) := by
    intro b hb
    obtain ⟨D, _, rfl⟩ := List.mem_map.1 hb
    exact r15SoundAxiomGuard_typed hg M env hM he D
  have ek : (P.map (r15SoundAxiomGuard g M env)).getD k (ginTt g) =
      ginEqI g (r15SoundEval g M env l) (r15SoundEval g M env r) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, hk, r15SoundAxiomGuard]
  let q := gsa14FragAndsNth hg (P.map (r15SoundAxiomGuard g M env)) hbs k p
  let q' : gsa14BoolProof g (ginEqI g (r15SoundEval g M env l) (r15SoundEval g M env r)) := ek ▸ q
  exact gsa14NatEqReflect hg (r15SoundEval_typed hg M env hM he l)
    (r15SoundEval_typed hg M env hM he r) q'.typed

/-- Rule conclusions retain actual proof terms. Non-equality judgements are
irrelevant to this one-carrier interpretation; no truth field is supplied. -/
def r15SoundHolds (g : Tm) (M env : Nat → Tm) : Judgement → Prop
  | .tmEq _ t u _ => Nonempty (gsa14NatEq g (r15SoundEval g M env t) (r15SoundEval g M env u))
  | .argsEq _ _ ss ts _ => Nonempty (gsa14NatEq g (r15SoundEvalL g M env ss) (r15SoundEvalL g M env ts))
  | _ => True

/-- Induction on the actual GAT derivation rules constructs internal proof
terms. In particular the axiom case uses only the finite validity guard. -/
theorem r15SoundRules {P : Pres} (hP : r15SoundGround P = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (r15SoundValid g M env P))
    {J : Judgement} (h : Derivable P J) : r15SoundHolds g M env J := by
  induction h with
  | @refl Γ t A _ _ => exact ⟨gsa14NatEqRefl hg (r15SoundEval_typed hg M env hM he t)⟩
  | symm _ ih => obtain ⟨w⟩ := ih; exact ⟨gsa14NatEqSymm hg w⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1⟩ := ih1
    obtain ⟨w2⟩ := ih2
    exact ⟨gsa14NatEqTrans hg w1 w2⟩
  | convEq _ _ ih _ => exact ih
  | @opCong Γ f Δ B σ τ _ _ ih =>
    obtain ⟨w⟩ := ih
    exact ⟨gsa14NatEqAp hg (hM f) w⟩
  | @ax Γ k Δ l r A σ hk _ _ =>
    obtain ⟨hl, hr⟩ := r15SoundGround_ax hP hk
    simp only [r15SoundHolds, r15SoundGround_subst σ l hl, r15SoundGround_subst σ r hr]
    exact ⟨r15SoundValidAx hg M env hM he P p hk⟩
  | argsEqNil _ _ => exact ⟨gsa14NatEqRefl hg (ginT_num hg 0)⟩
  | @argsEqCons Γ σ s t ss ts A Δ _ _ ih1 ih2 =>
    obtain ⟨w1⟩ := ih1
    obtain ⟨w2⟩ := ih2
    exact ⟨gsa14NatEqTrans hg
      (gsa14NatEqPairFirst hg (r15SoundEvalL_typed hg M env hM he ss) w1)
      (gsa14NatEqPairSecond hg (r15SoundEval_typed hg M env hM he t) w2)⟩
  | teleNil => trivial
  | teleCons => trivial
  | sortSym => trivial
  | var => trivial
  | op => trivial
  | conv => trivial
  | sortRefl => trivial
  | sortSymm => trivial
  | sortTrans => trivial
  | sortCong => trivial
  | sortAx => trivial
  | argsNil => trivial
  | argsCons => trivial

/-- Data-valued rule result, allowing the proof producer itself to compute
on the original Deriv rather than choosing a term from an existence proof. -/
def r15SoundResult (g : Tm) (M env : Nat → Tm) : Judgement → Type
  | .tmEq _ t u _ => gsa14NatEq g (r15SoundEval g M env t) (r15SoundEval g M env u)
  | .argsEq _ _ ss ts _ => gsa14NatEq g (r15SoundEvalL g M env ss) (r15SoundEvalL g M env ts)
  | _ => PUnit

/-- A computable proof producer by structural recursion on ACTUAL checked
derivations. Failed checks eliminate an impossible Boolean equation. Every
live equality branch explicitly constructs an object identity proof term. -/
def r15SoundBuild {P : Pres} (hP : r15SoundGround P = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (r15SoundValid g M env P)) (d : Deriv) :
    (J : Judgement) → check P J d = true → r15SoundResult g M env J :=
  match d with
  | .refl dt => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, _⟩ := h
    exact gsa14NatEqRefl hg (r15SoundEval_typed hg M env hM he t)
  | .symm d => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    exact gsa14NatEqSymm hg (r15SoundBuild hP hg M env hM he p d (.tmEq Γ u t A) h)
  | .trans middle d1 d2 => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    exact gsa14NatEqTrans hg
      (r15SoundBuild hP hg M env hM he p d1 (.tmEq Γ t middle A) h.1)
      (r15SoundBuild hP hg M env hM he p d2 (.tmEq Γ middle u A) h.2)
  | .convEq A d dAB => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    exact r15SoundBuild hP hg M env hM he p d (.tmEq Γ t u A) h.1
  | .opCong d => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨f', τ⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      exact gsa14NatEqAp hg (hM f) (r15SoundBuild hP hg M env hM he p d (.argsEq Γ σ σ τ Δ) h)
    · simp at h
  | .ax k σ dσ => by
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩ := h
      obtain ⟨hl, hr⟩ := r15SoundGround_ax hP hk
      simp only [r15SoundResult, r15SoundGround_subst σ l hl, r15SoundGround_subst σ r hr]
      exact r15SoundValidAx hg M env hM he P p hk
    · simp at h
  | .argsEqNil dΓ => by
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    exact gsa14NatEqRefl hg (ginT_num hg 0)
  | .argsEqCons d ds => by
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    exact gsa14NatEqTrans hg
      (gsa14NatEqPairFirst hg (r15SoundEvalL_typed hg M env hM he ss)
        (r15SoundBuild hP hg M env hM he p d (.tmEq Γ s t (A.subst σ)) h.1))
      (gsa14NatEqPairSecond hg (r15SoundEval_typed hg M env hM he t)
        (r15SoundBuild hP hg M env hM he p ds (.argsEq Γ σ ss ts Δ) h.2))
  | .teleNil => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .teleCons _ _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortSym _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .var _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .op _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .conv _ _ _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortRefl _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortSymm _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortTrans _ _ _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortCong _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .sortAx _ _ _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .argsNil _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
  | .argsCons _ _ => by intro J h; cases J <;> simp [check] at h <;> exact PUnit.unit
termination_by structural d

/-- A genuine computable object-language validity-to-identity function for
each accepted derivation, retaining its exact term and typing derivation. -/
def r15SoundChecked {P : Pres} (hP : r15SoundGround P = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    {Γ : Ctx} {t u : Tm} {A : Srt} (d : Deriv)
    (hc : check P (.tmEq Γ t u A) d = true) :
    gsa14NatImp g (r15SoundValid g M env P)
      (r15SoundEval g M env t) (r15SoundEval g M env u) := by
  let b := r15SoundValid g M env P
  have hb := r15SoundValid_typed hg M env hM he P
  have hB := gsa14Truth_typed hg hb
  have hE := ginT_ext hg hB
  have hs := ginT_p hg hB
  let MS := r15SoundSubM (ext g (gsa14Truth g b)) g (pS g (gsa14Truth g b)) M
  let ES := r15SoundSubEnv (ext g (gsa14Truth g b)) g (pS g (gsa14Truth g b)) env
  have hMS : ∀ f, GinT (MS f) (TmS (ext g (gsa14Truth g b)) (gskNN (ext g (gsa14Truth g b)))) :=
    fun f => gsa14NSubT hE hg hs (hM f)
  have hES : ∀ i, GinT (ES i) (TmS (ext g (gsa14Truth g b)) (giNatTy (ext g (gsa14Truth g b)))) :=
    fun i => gslT_subN hE hg hs (he i)
  have hInput := ginConv hE (ginT_q hg hB)
    ((gsa14Truth_sub hE hg hs hb).trans
      (gsa14Truth_cong hE (r15SoundValid_sub hE hg hs M env hM he P)))
  let p : gsa14BoolProof (ext g (gsa14Truth g b)) (r15SoundValid (ext g (gsa14Truth g b)) MS ES P) :=
    ⟨r15SoundValid_typed hE MS ES hMS hES P, _, hInput⟩
  let w := r15SoundBuild hP hE MS ES hMS hES p d (.tmEq Γ t u A) hc
  let w' := gsa14NatEqConvert hE w
    (gslT_subN hE hg hs (r15SoundEval_typed hg M env hM he t))
    (gslT_subN hE hg hs (r15SoundEval_typed hg M env hM he u))
    (r15SoundEval_sub hE hg hs M env hM he t).symm
    (r15SoundEval_sub hE hg hs M env hM he u).symm
  exact gsa14NatImpIntro hg hb (r15SoundEval_typed hg M env hM he t)
    (r15SoundEval_typed hg M env hM he u) w'

end Gat
end TreeCalculus
