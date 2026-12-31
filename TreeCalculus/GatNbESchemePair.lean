/-
# Deciding equality in the type theory: projections of a substituted pair

Two schemes of `GatNbEScheme`'s kind, in a module of their own so that their
kernel checks run in parallel with the others.

* `gnCtx_pr`, `gnPrSub`, `gnJ_eFstPair`, **`gnI_eFstPair`**   **`fst ((x, y)[s]) = x[s]`**
* `gnJ_eSndPair`, **`gnI_eSndPair`**   **`snd ((x, y)[s]) = y[s]`**

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- The context of the projection laws. -/
def gnCtx_pr : Ctx := [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 1)), TmS (v 0) (gnA (v 0) (v 2)),
  Sub emp (v 0)]
def gnPrSub : Tm := tmSub emp (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2)))
  (prTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4)) (v 5)

def gnJ_eFstPair : Judgement := .tmEq gnCtx_pr
    (fstTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2)) gnPrSub)
    (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 3) (v 5)) (TmS emp (gnA emp (v 1)))
theorem gnK_eFstPair : check TT.pres gnJ_eFstPair (gnAuto gnJ_eFstPair) = true := by decide +kernel

def gnJ_eSndPair : Judgement := .tmEq gnCtx_pr
    (sndTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2)) gnPrSub)
    (tmSub emp (v 0) (gnA (v 0) (v 2)) (v 4) (v 5)) (TmS emp (gnA emp (v 2)))
theorem gnK_eSndPair : check TT.pres gnJ_eSndPair (gnAuto gnJ_eSndPair) = true := by decide +kernel

/-! ## Instances -/

def gnI_eFstPair {g a b x y s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g b))) (hs : GnHas s (Sub emp g)) :
    GnEq (fstTm emp (gnA emp a) (gnA (gnE emp a) b)
        (tmSub emp g (gnA g (gnPrd0 a b)) (prTm g (gnA g a) (gnA (gnE g a) b) x y) s))
      (tmSub emp g (gnA g a) x s) (TmS emp (gnA emp a)) :=
  gnInst [g, a, b, x, y, s] _ gnK_eFstPair trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil))))))

def gnI_eSndPair {g a b x y s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g b))) (hs : GnHas s (Sub emp g)) :
    GnEq (sndTm emp (gnA emp a) (gnA (gnE emp a) b)
        (tmSub emp g (gnA g (gnPrd0 a b)) (prTm g (gnA g a) (gnA (gnE g a) b) x y) s))
      (tmSub emp g (gnA g b) y s) (TmS emp (gnA emp b)) :=
  gnInst [g, a, b, x, y, s] _ gnK_eSndPair trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil))))))

end Gat
end TreeCalculus
