/-
# Actual substitution compatibility and an inhabited open axiom schema

The source term/substitution are host data. The equalities below identify
actual constructed internal syntax, and produce actual giPres identities.
They are NOT a numeric-code substitution theorem or an internally quantified
soundness recursor. The precise open-axiom validity guard is evaluated in
the substituted environment, rather than reusing a ground validity guard.

The example declares r(x)=0 with a NONEMPTY axiom context. It is outside
r15SoundGround. Original rule certificates are constructed explicitly;
actual internal validity computes true for r=constant0 and false for
r=constant1, for every actual substitution list.

Not proved here. One internal quantifier over encoded substitution lists,
open-axiom whole-checker induction, dependent carriers/transport, literal
giPres typing certificates for these identity proofs, or runtime production.
-/
import TreeCalculus.GatInternalSound15Examples

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Missing substitution entries retain the original variable, exactly as Tm.subst. -/
def gipSubEnv (g : Tm) (M env : Nat → Tm) (σ : List Tm) : Nat → Tm :=
  fun i => r15SoundEval g M env (σ.getD i (.var i))

theorem gipSubEnv_typed {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (σ : List Tm) (i : Nat) :
    GinT (gipSubEnv g M env σ i) (TmS g (giNatTy g)) :=
  r15SoundEval_typed hg M env hM he _

mutual
/-- Host syntax equality, not a new judgemental equation added to giPres. -/
theorem gipEvalSubst_eq (g : Tm) (M env : Nat → Tm) (σ : List Tm) : ∀ t,
    r15SoundEval g M env (t.subst σ) = r15SoundEval g M (gipSubEnv g M env σ) t
  | .var _ => rfl
  | .op f ts => congrArg (gskApN g (M f)) (gipEvalSubstL_eq g M env σ ts)
theorem gipEvalSubstL_eq (g : Tm) (M env : Nat → Tm) (σ : List Tm) : ∀ ts,
    r15SoundEvalL g M env (Tm.substL σ ts) = r15SoundEvalL g M (gipSubEnv g M env σ) ts
  | [] => rfl
  | t :: ts => by
    simp only [Tm.substL, r15SoundEvalL, gipEvalSubst_eq g M env σ t, gipEvalSubstL_eq g M env σ ts]
end

theorem gipEvalSubst {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (σ : List Tm) (t : Tm) :
    GinE (r15SoundEval g M env (t.subst σ)) (r15SoundEval g M (gipSubEnv g M env σ) t)
      (TmS g (giNatTy g)) := by
  rw [gipEvalSubst_eq]
  exact .refl (r15SoundEval_typed hg M _ hM (gipSubEnv_typed hg M env hM he σ) t)

/-- Proper schema validity: evaluate ALL original axioms under the actual substituted environment. -/
def gipSchemaValid (g : Tm) (M env : Nat → Tm) (P : Pres) (σ : List Tm) : Tm :=
  r15SoundValid g M (gipSubEnv g M env σ) P

/-- Local soundness of an OPEN axiom instance, consuming its actual finite validity proof. -/
def gipAxiomFromValid {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g))) (P : Pres) (σ : List Tm)
    (p : gsa14BoolProof g (gipSchemaValid g M env P σ))
    {k : Nat} {Δ : Ctx} {l r : Tm} {A : Srt} (hk : P[k]? = some (.ax Δ l r A)) :
    gsa14NatEq g (r15SoundEval g M env (l.subst σ)) (r15SoundEval g M env (r.subst σ)) :=
  gsa14NatEqConvert hg
    (r15SoundValidAx hg M (gipSubEnv g M env σ) hM (gipSubEnv_typed hg M env hM he σ) P p hk)
    (r15SoundEval_typed hg M env hM he _) (r15SoundEval_typed hg M env hM he _)
    (gipEvalSubst hg M env hM he σ l).symm (gipEvalSubst hg M env hM he σ r).symm

def gipOpenP : Pres :=
  [.sort [], .op [] r15SoundSort, .op [] r15SoundSort, .op [r15SoundSort] r15SoundSort,
    .ax [r15SoundSort] (r15SoundR (.var 0)) r15SoundZero r15SoundSort]

theorem gipOpenP_not_ground : r15SoundGround gipOpenP = false := by decide +kernel
theorem gipOpenP_scoped : gipOpenP.scoped = true := by decide +kernel
theorem gipOpenP_wf : checkPres gipOpenP (autoPres gipOpenP) = true := by decide +kernel

def gipOpenJ (t : Tm) : Judgement := .tmEq [] (r15SoundR t) r15SoundZero r15SoundSort
def gipOpenD (t : Tm) (d : Deriv) : Deriv := .ax 4 [t] (.argsCons d (.argsNil .teleNil))

/-- An explicit family of original open-axiom rule certificates; no existential extraction. -/
theorem gipOpenD_checked (t : Tm) (d : Deriv)
    (hd : check gipOpenP (.tm [] t r15SoundSort) d = true) :
    check gipOpenP (gipOpenJ t) (gipOpenD t d) = true := by
  simpa [gipOpenP, gipOpenJ, gipOpenD, check, r15SoundR, r15SoundZero, r15SoundSort,
    Tm.subst, Tm.substL, Srt.subst] using hd

theorem gipOpenValid_compute {g : Tm} (hg : GinT g Con) (bad : Bool) (σ : List Tm) :
    GinE (gipSchemaValid g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) gipOpenP σ)
      (ginBLit g (!bad)) (TmS g (ginBo g)) := by
  let M := r15SoundExampleModel g bad
  let env := gipSubEnv g M (r15SoundExampleEnv g) σ
  have hM := r15SoundExampleModel_typed hg bad
  have he := gipSubEnv_typed hg M (r15SoundExampleEnv g) hM (fun i => ginT_num hg i) σ
  have hL := r15SoundEval_typed hg M env hM he (r15SoundR (.var 0))
  have hR := r15SoundEval_typed hg M env hM he r15SoundZero
  have eL : GinE (r15SoundEval g M env (r15SoundR (.var 0)))
      (giNum g (if bad then 1 else 0)) (TmS g (giNatTy g)) :=
    r15SoundConst_app hg (r15SoundEvalL_typed hg M env hM he [.var 0]) _
  have eR : GinE (r15SoundEval g M env r15SoundZero) (giNum g 0) (TmS g (giNatTy g)) :=
    r15SoundConst_app hg (ginT_num hg 0) 0
  have eAx := (gslCongEq hg hL hR eL eR).trans (gsa14EqNum hg (if bad then 1 else 0) 0)
  have hAx := ginT_eq hg hL hR
  have h00 := ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  have eLast := r15SoundAnd_compute hg hAx h00 (!bad) true
    (by cases bad <;> exact eAx) (gsa14EqNum hg 0 0)
  have hLast := gskT_ifB hg hAx h00 (ginT_false hg)
  have e3 := r15SoundAnd_compute hg (ginT_true hg) hLast true ((!bad) && true)
    (.refl (ginT_true hg)) eLast
  have h3 := gskT_ifB hg (ginT_true hg) hLast (ginT_false hg)
  have e2 := r15SoundAnd_compute hg (ginT_true hg) h3 true (true && ((!bad) && true))
    (.refl (ginT_true hg)) e3
  have h2 := gskT_ifB hg (ginT_true hg) h3 (ginT_false hg)
  have e1 := r15SoundAnd_compute hg (ginT_true hg) h2 true (true && (true && ((!bad) && true)))
    (.refl (ginT_true hg)) e2
  have h1 := gskT_ifB hg (ginT_true hg) h2 (ginT_false hg)
  have e0 := r15SoundAnd_compute hg (ginT_true hg) h1 true (true && (true && (true && ((!bad) && true))))
    (.refl (ginT_true hg)) e1
  cases bad <;> exact e0

def gipOpenValidity {g : Tm} (hg : GinT g Con) (σ : List Tm) :
    gsa14BoolProof g (gipSchemaValid g (r15SoundExampleModel g false) (r15SoundExampleEnv g) gipOpenP σ) :=
  ⟨r15SoundValid_typed hg _ _ (r15SoundExampleModel_typed hg false)
      (gipSubEnv_typed hg _ _ (r15SoundExampleModel_typed hg false) (fun i => ginT_num hg i) σ) gipOpenP,
    giRefl g (ginBo g) (ginTt g),
    ginConv hg (ginT_refl hg (ginT_bool hg) (ginT_true hg))
      (gsa14Truth_cong hg (gipOpenValid_compute hg false σ)).symm⟩

/-- Literal internal equality evidence for every actual instance of the open axiom. -/
def gipOpenIdentity {g : Tm} (hg : GinT g Con) (t : Tm) :
    gsa14NatEq g
      (r15SoundEval g (r15SoundExampleModel g false) (r15SoundExampleEnv g) (r15SoundR t))
      (r15SoundEval g (r15SoundExampleModel g false) (r15SoundExampleEnv g) r15SoundZero) :=
  gipAxiomFromValid hg _ _ (r15SoundExampleModel_typed hg false) (fun i => ginT_num hg i)
    gipOpenP [t] (gipOpenValidity hg [t]) (k := 4) (Δ := [r15SoundSort])
    (l := r15SoundR (.var 0)) (r := r15SoundZero) (A := r15SoundSort) rfl

/-- Nonempty original accepted instance with an actual open-axiom certificate. -/
theorem gipOpen_one_checked : check gipOpenP (gipOpenJ r15SoundOne)
    (gipOpenD r15SoundOne (tmD gipOpenP [] r15SoundOne)) = true :=
  gipOpenD_checked _ _ (by decide +kernel)

end Gat
end TreeCalculus
