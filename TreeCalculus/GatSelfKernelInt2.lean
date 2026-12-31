/-
# Internal zero-fuel equations for the GAT checker

The checker's recursion has a constant-false base. These equations are
judgements derivable in `giPres`, over every well-formed context and every
well-typed presentation and problem code. The Lean theorems construct those
judgements; they are not equations merely in the set model.

* **`gsk2_chkZero`**: `Γ ⊢ chk 0 p = (λ x. false) : Π ℕ Bool`.
* **`gsk2_chkZeroAp`**: `Γ ⊢ chk 0 p · x = false : Bool`.
* **`gsk2_chkSucc`**: the successor-fuel recursion unfolds to its step
  substituted with the predecessor and previous checker function.

Not proved here. Reduction of the outer closed function `gskChkF`, acceptance
of any derivation at positive fuel, fuel monotonicity, or internal soundness.
-/
import TreeCalculus.GatSelfKernelTyped
import TreeCalculus.GatSelfSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g p x n : Tm}

/-- The checker's zero-fuel recursion is its constant-false base in `giPres`. -/
theorem gsk2_chkZero (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g))) :
    GinE (gskChkI g (giZero g) p) (gskChkBase g) (TmS g (ginNB g)) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hb : GinT (gskChkBase g) (TmS g (ginNB g)) :=
    ginT_lam hg (ginT_nat hg) (ginT_bool hgN) (ginT_false hgN)
  have hs : GinT (gskChkStep g p) (TmS (ginEH g) (ginNB (ginEH g))) :=
    ginT_lam hh (ginT_nat hh) (ginT_bool hk) (gskT_chkBody hg hp)
  exact gslS_recZero hg hb hs

/-- The successor-fuel checker unfolds to the explicitly substituted step. -/
theorem gsk2_chkSucc (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g)))
    (hn : GinT n (TmS g (giNatTy g))) :
    GinE (gskChkI g (giSucc g n) p)
      (tmSub g (ginEH g) (ginNB (ginEH g)) (gskChkStep g p)
        (pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (gskChkI g n p)))
      (TmS g (ginNB g)) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginEH g) Con := ginT_ext hgN (ginT_NB hgN)
  have hk : GinT (ginEK g) Con := ginT_NE hh
  have hb : GinT (gskChkBase g) (TmS g (ginNB g)) :=
    ginT_lam hg (ginT_nat hg) (ginT_bool hgN) (ginT_false hgN)
  have hs : GinT (gskChkStep g p) (TmS (ginEH g) (ginNB (ginEH g))) :=
    ginT_lam hh (ginT_nat hh) (ginT_bool hk) (gskT_chkBody hg hp)
  exact gslS_recSucc hg hb hs hn

/-- Applying the zero-fuel checker to any natural code computes to false. -/
theorem gsk2_chkZeroAp (hg : GinT g Con) (hp : GinT p (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApB g (gskChkI g (giZero g) p) x) (ginFf g) (TmS g (ginBo g)) := by
  have hgN := ginT_NE hg
  have hs := ginT_sgN hg hx
  have e1 := gslCongApl hg (gsk2_chkZero hg hp) (.refl hx) hx
  have e2 := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hgN) (ginT_false hgN) hx)
    (ginBoolSub hg hgN hs)
  exact e1.trans (e2.trans (gslS_falseSub hg hgN hs))

end
end Gat
end TreeCalculus
