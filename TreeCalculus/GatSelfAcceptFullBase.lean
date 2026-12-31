/-
# Boolean-valued function iteration and literal checker binders

Fuel iteration is treated by object equations under arbitrary typed CwF
substitutions. The presentation, recursive function, and problem binder are
computed using the actual lifted substitution and successor pair.

* **`gsa14BIterCompute`**: computing base and one computing substituted step
  yield computation of the literal Boolean-function recursor at every numeral.
* **`gsa14BBaseCompute`**: the actual checker base computes false under every
  typed substitution and on every numeral-valued argument term.

Not proved here. Whole checker computation or one uniform internal fuel
monotonicity term. This is a Lean induction constructing object equations.
-/
import TreeCalculus.GatSelfAcceptRel

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The Boolean-function step context with its problem binder. -/
theorem gsa14BKT {g : Tm} (hg : GinT g Con) : GinT (ginEK g) Con := ginT_NE (gslT_EH hg)

def gsa14BSub (g d s f : Tm) : Tm := tmSub g d (ginNB d) f s

def gsa14BIter (d z st : Tm) (k : Nat) : Tm :=
  giRec d (ginNB (giNE d)) z st (giNum d k)

/-- Current-context computation on all numeral-valued argument terms. -/
def gsa14BRun (g f : Tm) (F : Nat → Bool) : Prop :=
  ∀ {u : Tm} {i : Nat}, GinT u (TmS g (giNatTy g)) →
    GinE u (giNum g i) (TmS g (giNatTy g)) →
    GinE (gskApB g f u) (ginBLit g (F i)) (TmS g (ginBo g))

/-- The actual substitution into the original step after successor unfolding. -/
def gsa14BAtStep (g d s m f : Tm) : Tm :=
  compS g (ginEH g) (ginEH d)
    (pair g (giNE g) (ginNB (giNE g)) (giSgN g m) f) (gslLL g d s)

section
variable {g h d s t f z st : Tm}

theorem gsa14BSubT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) : GinT (gsa14BSub g d s f) (TmS g (ginNB g)) :=
  gsa14SubNBT hg hd hs hf

theorem gsa14BComp2 (hg : GinT g Con) (hh : GinT h Con) (hd : GinT d Con)
    (hs : GinT s (Sub g h)) (ht : GinT t (Sub h d)) (hf : GinT f (TmS d (ginNB d))) :
    GinE (gsa14BSub g h s (gsa14BSub h d t f))
      (gsa14BSub g d (compS g h d s t) f) (TmS g (ginNB g)) :=
  gsa14CompNB hg hh hd hs ht hf

/-- Reindex an iterator at a numeral; no naturality of its step is assumed. -/
theorem gsa14BIterSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT z (TmS d (ginNB d))) (hst : GinT st (TmS (ginEH d) (ginNB (ginEH d)))) (k : Nat) :
    GinE (gsa14BSub g d s (gsa14BIter d z st k))
      (giRec g (ginNB (giNE g)) (gsa14BSub g d s z)
        (gsa14BSub (ginEH g) (ginEH d) (gslLL g d s) st) (giNum g k))
      (TmS g (ginNB g)) :=
  (gslS_recSub hg hd hs hz hst (ginT_num hd k)).trans
    (gslCongRec ginNB ginT_NB ginNBSub hg (.refl (gsa14BSubT hg hd hs hz))
      (.refl (gsa14BSubT (gslT_EH hg) (gslT_EH hd) (gslT_LL hg hd hs) hst))
      (ginNumSub hg hd hs k) (gslT_subN hg hd hs (ginT_num hd k)))

/-- Induction producing actual iterator-computation equations under substitution. -/
theorem gsa14BIterCompute (hd : GinT d Con) (hz : GinT z (TmS d (ginNB d)))
    (hst : GinT st (TmS (ginEH d) (ginNB (ginEH d)))) (F : Nat → Nat → Bool) (H : Tm → Tm → Prop)
    (hbase : ∀ {g s : Tm}, GinT g Con → GinT s (Sub g d) → H g s → gsa14BRun g (gsa14BSub g d s z) (F 0))
    (hstep : ∀ {g s f : Tm} (k : Nat), GinT g Con → GinT s (Sub g d) → H g s →
      GinT f (TmS g (ginNB g)) → gsa14BRun g f (F k) →
      gsa14BRun g (gsa14BSub g (ginEH d) (gsa14BAtStep g d s (giNum g k) f) st) (F (k + 1))) :
    ∀ (k : Nat) {g s : Tm}, GinT g Con → GinT s (Sub g d) → H g s →
      gsa14BRun g (gsa14BSub g d s (gsa14BIter d z st k)) (F k) := by
  intro k
  induction k with
  | zero =>
    intro g s hg hs henv u i hu eu
    have hL := gslT_LL hg hd hs
    have hz' := gsa14BSubT hg hd hs hz
    have hs' := gsa14BSubT (gslT_EH hg) (gslT_EH hd) hL hst
    exact (gslCongApl hg ((gsa14BIterSub hg hd hs hz hst 0).trans (gslS_recZero hg hz' hs'))
      (.refl hu) hu).trans (hbase hg hs henv hu eu)
  | succ k ih =>
    intro g s hg hs henv u i hu eu
    have hH := gslT_EH hg
    have hD := gslT_EH hd
    have hL := gslT_LL hg hd hs
    have hz' := gsa14BSubT hg hd hs hz
    have hs' := gsa14BSubT hH hD hL hst
    let rr := giRec g (ginNB (giNE g)) (gsa14BSub g d s z)
      (gsa14BSub (ginEH g) (ginEH d) (gslLL g d s) st) (giNum g k)
    have hrr : GinT rr (TmS g (ginNB g)) :=
      ginT_recC ginNB ginT_NB ginNBSub hg hz' hs' (ginT_num hg k)
    have er := gsa14BIterSub hg hd hs hz hst k
    have hr : gsa14BRun g rr (F k) := by
      intro v j hv ev
      exact (gslCongApl hg er.symm (.refl hv) hv).trans (ih hg hs henv hv ev)
    have hτ := ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg (ginT_num hg k))
      (ginConv hg hrr (ginNBSub hg (ginT_NE hg) (ginT_sgN hg (ginT_num hg k))).symm)
    have e1 := (gsa14BIterSub hg hd hs hz hst (k + 1)).trans
      ((gslS_recSucc hg hz' hs' (ginT_num hg k)).trans (gsa14BComp2 hg hH hD hτ hL hst))
    exact (gslCongApl hg e1 (.refl hu) hu).trans (hstep k hg hs henv hrr hr hu eu)

end

/-- The actual substitution into the body of a recursive step's lambda. -/
def gsa14BBodyAt (g d s m f u : Tm) : Tm :=
  compS g (giNE g) (ginEK d) (giSgN g u)
    (gslLN g (ginEH d) (gsa14BAtStep g d s m f))

def gsa14BBodyCtx : Ctx :=
  [Con, Con, Sub (v 0) (v 1), TmS (v 1) (giNatTy (v 1)),
    TmS (v 0) (giNatTy (v 0)), TmS (v 0) (ginNB (v 0)), TmS (v 0) (giNatTy (v 0))]

set_option maxHeartbeats 0 in
theorem gsa14BUpAt_c : gseOK gsa14BBodyCtx
    (gsa14SN (v 0) (ginEK (v 1)) (gsa14BBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (gskChkP (v 1) (v 3)))
    (gsa14SN (v 0) (v 1) (v 2) (v 3)) (TmS (v 0) (giNatTy (v 0))) := by
  unfold gseOK
  decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14BRvAt_c : gseOK gsa14BBodyCtx
    (gsa14BSub (v 0) (ginEK (v 1)) (gsa14BBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (gskChkR (v 1)))
    (v 5) (TmS (v 0) (ginNB (v 0))) := by
  unfold gseOK
  decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14BLvAt_c : gseOK gsa14BBodyCtx
    (gsa14SN (v 0) (ginEK (v 1)) (gsa14BBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (ginEB (v 1)))
    (v 6) (TmS (v 0) (giNatTy (v 0))) := by
  unfold gseOK
  decide +kernel

section
variable {g d s m f u p n x : Tm} {P N X : Nat}

theorem gsa14BAtStepT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (ginNB g))) :
    GinT (gsa14BAtStep g d s m f) (Sub g (ginEH d)) :=
  ginT_comp hg (gslT_EH hg) (gslT_EH hd)
    (ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hm)
      (ginConv hg hf (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hm)).symm))
    (gslT_LL hg hd hs)

theorem gsa14BBodyAtT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (ginNB g)))
    (hu : GinT u (TmS g (giNatTy g))) : GinT (gsa14BBodyAt g d s m f u) (Sub g (ginEK d)) :=
  ginT_comp hg (ginT_NE hg) (gsa14BKT hd) (ginT_sgN hg hu)
    (gslT_LN hg (gslT_EH hd) (gsa14BAtStepT hg hd hs hm hf))


/-- The literal false base computes under every substitution. -/
theorem gsa14BBaseCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    gsa14BRun g (gsa14BSub g d s (gskChkBase d)) (fun _ => false) := by
  intro u i hu _
  have hκ := ginT_comp hg (ginT_NE hg) (ginT_NE hd) (ginT_sgN hg hu) (gslT_LN hg hd hs)
  exact (gsa14SubLamApp hg hd hs (ginT_false (ginT_NE hd)) hu).trans
    (gslS_falseSub hg (ginT_NE hd) hκ)

end
end Gat
end TreeCalculus
