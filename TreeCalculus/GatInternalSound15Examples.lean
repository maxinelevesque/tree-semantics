/-
# A finite two-point unary presentation and explicit internal controls

The two constants remain distinguishable while a unary operation sends
both generators to zero. Congruence and two axiom uses prove r(r(1))=0.
The actual GAT checker accepts this certificate and the presentation's
well-formedness evidence. The represented natural model distinguishes
0=1. For every actual candidate the relative checker sentence internally
implies false for that equation. Changing r to constant one makes the
precise finite model-validity premise compute false.

Not proved here. A single internal theorem quantifying over arbitrary
numeric candidate codes, rather than the explicit candidate-indexed proof
producer. This finite ground presentation does not assert r(x)=0 for all
variables or claim soundness for arbitrary open axiom schemas.
-/
import TreeCalculus.GatInternalSound15Instances

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def r15SoundZero : Tm := .op 1 []
def r15SoundOne : Tm := .op 2 []
def r15SoundR (t : Tm) : Tm := .op 3 [t]

def r15SoundExampleP : Pres := r15SoundPres [0, 0, 1]
  [(r15SoundR r15SoundZero, r15SoundZero), (r15SoundR r15SoundOne, r15SoundZero)]

theorem r15SoundExample_ground : r15SoundGround r15SoundExampleP = true := by decide +kernel
theorem r15SoundExample_scoped : r15SoundExampleP.scoped = true := by decide +kernel
theorem r15SoundExample_wfCheck : checkPres r15SoundExampleP (autoPres r15SoundExampleP) = true := by decide +kernel

def r15SoundExampleJ : Judgement := .tmEq [] (r15SoundR (r15SoundR r15SoundOne)) r15SoundZero r15SoundSort

def r15SoundExampleD : Deriv :=
  .trans (r15SoundR r15SoundZero)
    (.opCong (eqsD r15SoundExampleP [] [axD r15SoundExampleP [] 5 []]))
    (axD r15SoundExampleP [] 4 [])

theorem r15SoundExample_checked : check r15SoundExampleP r15SoundExampleJ r15SoundExampleD = true := by decide +kernel

def r15SoundFalseJ : Judgement := .tmEq [] r15SoundZero r15SoundOne r15SoundSort
def r15SoundWrongD : Deriv := axD r15SoundExampleP [] 4 []

theorem r15SoundWrong_checked : check r15SoundExampleP r15SoundFalseJ r15SoundWrongD = false := by decide +kernel

/-- A syntax-valid false equation is still rejected for this certificate. -/
theorem r15SoundFalse_typed :
    check r15SoundExampleP (.tm [] r15SoundZero r15SoundSort) (tmD r15SoundExampleP [] r15SoundZero) = true ∧
    check r15SoundExampleP (.tm [] r15SoundOne r15SoundSort) (tmD r15SoundExampleP [] r15SoundOne) = true := by decide +kernel

def r15SoundExampleModel (g : Tm) (bad : Bool) : Nat → Tm :=
  r15SoundTable g [r15SoundConst g 0, r15SoundConst g 0, r15SoundConst g 1,
    r15SoundConst g (if bad then 1 else 0)]

def r15SoundExampleEnv (g : Tm) (i : Nat) : Tm := giNum g i

theorem r15SoundExampleModel_typed {g : Tm} (hg : GinT g Con) (bad : Bool) (f : Nat) :
    GinT (r15SoundExampleModel g bad f) (TmS g (gskNN g)) := by
  apply r15SoundTable_typed hg
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact r15SoundConst_typed hg _

theorem r15SoundConst_app {g u : Tm} (hg : GinT g Con)
    (hu : GinT u (TmS g (giNatTy g))) (k : Nat) :
    GinE (gskApN g (r15SoundConst g k) u) (giNum g k) (TmS g (giNatTy g)) :=
  (ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_nat (ginT_NE hg))
    (ginT_num (ginT_NE hg) k) hu) (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hu))).trans
      (ginNumSub hg (ginT_NE hg) (ginT_sgN hg hu) k)

theorem r15SoundExample_zero {g : Tm} (hg : GinT g Con) (bad : Bool) :
    GinE (r15SoundEval g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) r15SoundZero)
      (giNum g 0) (TmS g (giNatTy g)) := by
  exact r15SoundConst_app hg (ginT_num hg 0) 0

theorem r15SoundExample_one {g : Tm} (hg : GinT g Con) (bad : Bool) :
    GinE (r15SoundEval g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) r15SoundOne)
      (giNum g 1) (TmS g (giNatTy g)) := by
  exact r15SoundConst_app hg (ginT_num hg 0) 1

theorem r15SoundExample_r {g : Tm} (hg : GinT g Con) (bad : Bool) (t : Tm) :
    GinE (r15SoundEval g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) (r15SoundR t))
      (giNum g (if bad then 1 else 0)) (TmS g (giNatTy g)) := by
  exact r15SoundConst_app hg (r15SoundEvalL_typed hg (r15SoundExampleModel g bad) (r15SoundExampleEnv g)
    (r15SoundExampleModel_typed hg bad) (fun i => ginT_num hg i) [t]) _

/-- Literal finite Boolean conjunction computation, with all operands typed. -/
theorem r15SoundAnd_compute {g p q : Tm} (hg : GinT g Con)
    (hp : GinT p (TmS g (ginBo g))) (hq : GinT q (TmS g (ginBo g))) (a b : Bool)
    (ep : GinE p (ginBLit g a) (TmS g (ginBo g)))
    (eq : GinE q (ginBLit g b) (TmS g (ginBo g))) :
    GinE (gskAnd (gskAlgT g) p q) (ginBLit g (a && b)) (TmS g (ginBo g)) := by
  have hB : GinT (ginBLit g b) (TmS g (ginBo g)) := by cases b <;> first | exact ginT_true hg | exact ginT_false hg
  have e := gslCongIf hg eq (.refl (ginT_false hg)) ep hp
  cases a with
  | false => exact e.trans (gslS_ifFalse hg hB (ginT_false hg))
  | true => exact e.trans (gseS_ifTrueB hg hB (ginT_false hg))

theorem r15SoundAnds_append_true {g : Tm} (hg : GinT g Con) (bs : List Tm)
    (hbs : ∀ b ∈ bs, GinT b (TmS g (ginBo g))) :
    GinE (gsa14FragAnds (gskAlgT g) (bs ++ [ginTt g]))
      (gsa14FragAnds (gskAlgT g) bs) (TmS g (ginBo g)) := by
  induction bs with
  | nil => exact gseS_ifTrueB hg (ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)) (ginT_false hg)
  | cons b bs ih =>
    exact gslCongIf hg (ih (fun c hc => hbs c (by simp [hc])))
      (.refl (ginT_false hg)) (.refl (hbs b (by simp))) (hbs b (by simp))

theorem r15SoundExample_axiom_compute {g : Tm} (hg : GinT g Con) (bad : Bool) (t : Tm) :
    GinE (ginEqI g
      (r15SoundEval g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) (r15SoundR t))
      (r15SoundEval g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) r15SoundZero))
      (ginBLit g (!bad)) (TmS g (ginBo g)) := by
  have hM := r15SoundExampleModel_typed hg bad
  have he := fun i => ginT_num hg i
  have e := (gslCongEq hg (r15SoundEval_typed hg _ _ hM he (r15SoundR t))
    (r15SoundEval_typed hg _ _ hM he r15SoundZero)
    (r15SoundExample_r hg bad t) (r15SoundExample_zero hg bad)).trans
    (gsa14EqNum hg (if bad then 1 else 0) 0)
  cases bad <;> exact e

/-- The SAME explicit finite validity premise is true in the good model
and false in the invalid interpretation, by internal computation. -/
theorem r15SoundExample_valid_compute {g : Tm} (hg : GinT g Con) (bad : Bool) :
    GinE (r15SoundValid g (r15SoundExampleModel g bad) (r15SoundExampleEnv g) r15SoundExampleP)
      (ginBLit g (!bad)) (TmS g (ginBo g)) := by
  have hM := r15SoundExampleModel_typed hg bad
  have he := fun i => ginT_num hg i
  let a4 : Decl := .ax [] (r15SoundR r15SoundZero) r15SoundZero r15SoundSort
  let a5 : Decl := .ax [] (r15SoundR r15SoundOne) r15SoundZero r15SoundSort
  have h4 := r15SoundAxiomGuard_typed hg _ _ hM he a4
  have h5 := r15SoundAxiomGuard_typed hg _ _ hM he a5
  have h00 := ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  have e00 : GinE (ginEqI g (giNum g 0) (giNum g 0)) (ginTt g) (TmS g (ginBo g)) := gsa14EqNum hg 0 0
  have e5 := r15SoundAnd_compute hg h5 h00 (!bad) true (r15SoundExample_axiom_compute hg bad r15SoundOne) e00
  have e4 := r15SoundAnd_compute hg h4 (gskT_ifB hg h5 h00 (ginT_false hg)) (!bad) ((!bad) && true)
    (r15SoundExample_axiom_compute hg bad r15SoundZero) e5
  have h45 := gskT_ifB hg h4 (gskT_ifB hg h5 h00 (ginT_false hg)) (ginT_false hg)
  have e3 := r15SoundAnd_compute hg (ginT_true hg) h45 true ((!bad) && ((!bad) && true)) (.refl (ginT_true hg)) e4
  have h345 := gskT_ifB hg (ginT_true hg) h45 (ginT_false hg)
  have e2 := r15SoundAnd_compute hg (ginT_true hg) h345 true (true && ((!bad) && ((!bad) && true)))
    (.refl (ginT_true hg)) e3
  have h2345 := gskT_ifB hg (ginT_true hg) h345 (ginT_false hg)
  have e1 := r15SoundAnd_compute hg (ginT_true hg) h2345 true (true && (true && ((!bad) && ((!bad) && true))))
    (.refl (ginT_true hg)) e2
  have h12345 := gskT_ifB hg (ginT_true hg) h2345 (ginT_false hg)
  have e0 := r15SoundAnd_compute hg (ginT_true hg) h12345 true (true && (true && (true && ((!bad) && ((!bad) && true)))))
    (.refl (ginT_true hg)) e1
  cases bad <;> exact e0

/-- A concrete computable object proof, not a selected existence witness. -/
def r15SoundExampleProof : gsa14NatImp Examples.TT.emp
    (r15SoundValid Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
      (r15SoundExampleEnv Examples.TT.emp) r15SoundExampleP)
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
      (r15SoundExampleEnv Examples.TT.emp) (r15SoundR (r15SoundR r15SoundOne)))
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
      (r15SoundExampleEnv Examples.TT.emp) r15SoundZero) :=
  r15SoundChecked r15SoundExample_ground ginT_emp _ _ (r15SoundExampleModel_typed ginT_emp false)
    (fun i => ginT_num ginT_emp i) r15SoundExampleD r15SoundExample_checked

def r15SoundExamplePf : Tm := r15SoundExampleProof.term
theorem r15SoundExamplePf_typed : GinT r15SoundExamplePf
    (TmS Examples.TT.emp (gsa14NatImpF Examples.TT.emp
      (r15SoundValid Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
        (r15SoundExampleEnv Examples.TT.emp) r15SoundExampleP)
      (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
        (r15SoundExampleEnv Examples.TT.emp) (r15SoundR (r15SoundR r15SoundOne)))
      (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false)
        (r15SoundExampleEnv Examples.TT.emp) r15SoundZero))) := r15SoundExampleProof.typed

/-- Every original candidate gets an internal rejection consequence for
the well-typed but false equation. d is an actual Deriv, not a new grammar. -/
def r15SoundNoFalseCandidate {g : Tm} (hg : GinT g Con) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    gsa14MonoWitness g
      (r15SoundGuard g (r15SoundExampleModel g false) (r15SoundExampleEnv g)
        r15SoundExampleP r15SoundFalseJ d n) (ginFf g) :=
  r15SoundReject hg
    (r15SoundInternalInstance r15SoundExample_ground hg _ _ (r15SoundExampleModel_typed hg false)
      (fun i => ginT_num hg i) [] r15SoundZero r15SoundOne r15SoundSort d n hn)
    0 1 (by decide) (r15SoundExample_zero hg false) (r15SoundExample_one hg false)

/-- Model validity is discharged by its actual internal computation. The
remaining premise is exactly acceptance by the original numeric checker. -/
def r15SoundNoFalseChecker {g : Tm} (hg : GinT g Con) (d : Deriv) (n : Nat) (hn : gskHt d < n) :
    gsa14MonoWitness g (r15SoundChecker g r15SoundExampleP r15SoundFalseJ d n) (ginFf g) := by
  let w := r15SoundNoFalseCandidate hg d n hn
  have hV := r15SoundValid_typed hg _ _ (r15SoundExampleModel_typed hg false) (fun i => ginT_num hg i) r15SoundExampleP
  have hC := r15SoundChecker_typed hg r15SoundExampleP r15SoundFalseJ d n
  have eG := (gslCongIf hg (.refl hC) (.refl (ginT_false hg))
    (r15SoundExample_valid_compute hg false) hV).trans (gseS_ifTrueB hg hC (ginT_false hg))
  exact ⟨hC, ginT_false hg, w.term,
    ginConv hg w.typed (gsa14MonoF_cong hg eG (.refl (ginT_false hg)))⟩

def r15SoundNoFalseCheckerPf (d : Deriv) : Tm :=
  (r15SoundNoFalseChecker ginT_emp d (gskHt d + 1) (Nat.lt_succ_self _)).term

theorem r15SoundNoFalseCheckerPf_typed (d : Deriv) :
    GinT (r15SoundNoFalseCheckerPf d) (TmS Examples.TT.emp
      (gsa14MonoF Examples.TT.emp (r15SoundChecker Examples.TT.emp r15SoundExampleP r15SoundFalseJ d (gskHt d + 1))
        (ginFf Examples.TT.emp))) :=
  (r15SoundNoFalseChecker ginT_emp d (gskHt d + 1) (Nat.lt_succ_self _)).typed

/-- Invalid model: even an actual accepted axiom forces its displayed
validity premise to imply false internally. -/
def r15SoundInvalidModel {g : Tm} (hg : GinT g Con) :
    gsa14MonoWitness g (r15SoundValid g (r15SoundExampleModel g true) (r15SoundExampleEnv g) r15SoundExampleP)
      (ginFf g) :=
  r15SoundReject hg
    (r15SoundChecked r15SoundExample_ground hg _ _ (r15SoundExampleModel_typed hg true)
      (fun i => ginT_num hg i) (axD r15SoundExampleP [] 4 [])
      (by decide +kernel : check r15SoundExampleP (.tmEq [] (r15SoundR r15SoundZero) r15SoundZero r15SoundSort)
        (axD r15SoundExampleP [] 4 []) = true))
    1 0 (by decide) (r15SoundExample_r hg true r15SoundZero) (r15SoundExample_zero hg true)

end Gat
end TreeCalculus
