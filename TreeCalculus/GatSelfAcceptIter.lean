/-
# Numeral computation for natural-valued function iteration

This object-derivation induction rule isolates the shared recursor mechanics
of coded substitution and append. Its hypotheses concern the literal base
and a single substituted step with an arbitrary computing predecessor.
They do not assume the computation theorem for the resulting iterator.

* **`gsa14NIterCompute`**: if a literal base computes `F 0` and every literal
  step takes a function computing `F k` to one computing `F (k+1)`, the actual
  `natrec` at every numeral `k`, under every typed substitution, computes `F k`.

Not proved here. The append or coded-substitution step hypotheses, the full
checker computation schema, or a uniform internal correctness term. The
induction here is in Lean and constructs object equations.
-/
import TreeCalculus.GatSelfAcceptNatFun

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14NSub (g d s f : Tm) : Tm := tmSub g d (gskNN d) f s

def gsa14NIter (d z st : Tm) (k : Nat) : Tm :=
  giRec d (gskNN (giNE d)) z st (giNum d k)

/-- Current-context computation on all numeral-valued argument terms. -/
def gsa14NRun (g f : Tm) (F : Nat → Nat) : Prop :=
  ∀ {u : Tm} {i : Nat}, GinT u (TmS g (giNatTy g)) →
    GinE u (giNum g i) (TmS g (giNatTy g)) →
    GinE (gskApN g f u) (giNum g (F i)) (TmS g (giNatTy g))

/-- The actual substitution into the original step after successor unfolding. -/
def gsa14NAtStep (g d s m f : Tm) : Tm :=
  compS g (gskH g) (gskH d)
    (pair g (giNE g) (gskNN (giNE g)) (giSgN g m) f) (gsa14NLL g d s)

set_option maxHeartbeats 0 in
theorem gsa14NComp2_c : gseOK
    [Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2), TmS (v 2) (gskNN (v 2))]
    (gsa14NSub (v 0) (v 1) (v 3) (gsa14NSub (v 1) (v 2) (v 4) (v 5)))
    (gsa14NSub (v 0) (v 2) (compS (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5))
    (TmS (v 0) (gskNN (v 0))) := by unfold gseOK; decide +kernel

section
variable {g h d s t f z st : Tm}

theorem gsa14NSubT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) : GinT (gsa14NSub g d s f) (TmS g (gskNN g)) :=
  ginConv hg (ginT_tmSub hg hd (gskT_NN hd) hf hs) (gskNNSub hg hd hs)

theorem gsa14NComp2 (hg : GinT g Con) (hh : GinT h Con) (hd : GinT d Con)
    (hs : GinT s (Sub g h)) (ht : GinT t (Sub h d)) (hf : GinT f (TmS d (gskNN d))) :
    GinE (gsa14NSub g h s (gsa14NSub h d t f))
      (gsa14NSub g d (compS g h d s t) f) (TmS g (gskNN g)) :=
  ginStepInst gsa14NComp2_c [g, h, d, s, t, f]
    (.argsCons hg (.argsCons hh (.argsCons hd (.argsCons hs (.argsCons ht (.argsCons hf (.argsNil .teleNil)))))))

/-- Reindex an iterator at a numeral; no naturality of its step is assumed. -/
theorem gsa14NIterSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT z (TmS d (gskNN d))) (hst : GinT st (TmS (gskH d) (gskNN (gskH d)))) (k : Nat) :
    GinE (gsa14NSub g d s (gsa14NIter d z st k))
      (giRec g (gskNN (giNE g)) (gsa14NSub g d s z)
        (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) st) (giNum g k))
      (TmS g (gskNN g)) :=
  (gsa14NRecSub hg hd hs hz hst (ginT_num hd k)).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (.refl (gsa14NSubT hg hd hs hz))
      (.refl (gsa14NSubT (gskT_H hg) (gskT_H hd) (gsa14NLLT hg hd hs) hst))
      (ginNumSub hg hd hs k) (gslT_subN hg hd hs (ginT_num hd k)))

/-- Induction producing actual iterator-computation equations under substitution. -/
theorem gsa14NIterCompute (hd : GinT d Con) (hz : GinT z (TmS d (gskNN d)))
    (hst : GinT st (TmS (gskH d) (gskNN (gskH d)))) (F : Nat → Nat → Nat) (H : Tm → Tm → Prop)
    (hbase : ∀ {g s : Tm}, GinT g Con → GinT s (Sub g d) → H g s → gsa14NRun g (gsa14NSub g d s z) (F 0))
    (hstep : ∀ {g s f : Tm} (k : Nat), GinT g Con → GinT s (Sub g d) → H g s →
      GinT f (TmS g (gskNN g)) → gsa14NRun g f (F k) →
      gsa14NRun g (gsa14NSub g (gskH d) (gsa14NAtStep g d s (giNum g k) f) st) (F (k + 1))) :
    ∀ (k : Nat) {g s : Tm}, GinT g Con → GinT s (Sub g d) → H g s →
      gsa14NRun g (gsa14NSub g d s (gsa14NIter d z st k)) (F k) := by
  intro k
  induction k with
  | zero =>
    intro g s hg hs henv u i hu eu
    have hL := gsa14NLLT hg hd hs
    have hz' := gsa14NSubT hg hd hs hz
    have hs' := gsa14NSubT (gskT_H hg) (gskT_H hd) hL hst
    exact (gsa14NAplCong hg ((gsa14NIterSub hg hd hs hz hst 0).trans (gsa14NRecZero hg hz' hs'))
      (.refl hu) hu).trans (hbase hg hs henv hu eu)
  | succ k ih =>
    intro g s hg hs henv u i hu eu
    have hH := gskT_H hg
    have hD := gskT_H hd
    have hL := gsa14NLLT hg hd hs
    have hz' := gsa14NSubT hg hd hs hz
    have hs' := gsa14NSubT hH hD hL hst
    let rr := giRec g (gskNN (giNE g)) (gsa14NSub g d s z)
      (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) st) (giNum g k)
    have hrr : GinT rr (TmS g (gskNN g)) :=
      ginT_recC gskNN gskT_NN gskNNSub hg hz' hs' (ginT_num hg k)
    have er := gsa14NIterSub hg hd hs hz hst k
    have hr : gsa14NRun g rr (F k) := by
      intro v j hv ev
      exact (gsa14NAplCong hg er.symm (.refl hv) hv).trans (ih hg hs henv hv ev)
    have hτ := ginT_pair hg (ginT_NE hg) (gskT_NN (ginT_NE hg)) (ginT_sgN hg (ginT_num hg k))
      (ginConv hg hrr (gskNNSub hg (ginT_NE hg) (ginT_sgN hg (ginT_num hg k))).symm)
    have e1 := (gsa14NIterSub hg hd hs hz hst (k + 1)).trans
      ((gsa14NRecSucc hg hz' hs' (ginT_num hg k)).trans (gsa14NComp2 hg hH hD hτ hL hst))
    exact (gsa14NAplCong hg e1 (.refl hu) hu).trans (hstep k hg hs henv hrr hr hu eu)

end
end Gat
end TreeCalculus
