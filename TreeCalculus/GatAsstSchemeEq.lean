/-
# The assistant: equations over an arbitrary context, the simple ones

Schemes of `GatAsstScheme`'s kind (open judgements of `TT.pres`, derived by
the elaborator of `GatNbE`, checked by `check` in the kernel, instantiated by
`gnInst`), for the substitution calculus at an arbitrary target
`σ : Sub g' g` and for the β- and η-laws that need no hand-given steps.

* `gjI_eVarZ`   **`q[⟨σ, u⟩] = u`**
* `gjI_eVarS`   **`x[p][⟨σ, u⟩] = x[σ]`**
* `gjI_eComp`   **`t[σ][τ] = t[σ ∘ τ]`**
* `gjI_eId`     **`t[id] = t`**
* `gjI_eTrue`, `gjI_eFalse`   `true[σ] = true`, `false[σ] = false`
* `gjI_eIte`    `(if b x y)[σ] = if b[σ] x[σ] y[σ]`
* `gjI_eIfT`, `gjI_eIfF`      `if true x y = x`, `if false x y = y`, over any context
* `gjI_etaPrd`  **`t = (fst t, snd t)`**, η for pairs, over any context

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

def gjJ_eVarZ : Judgement := .tmEq [Con, Con, Ty emp, Sub (v 0) (v 1), TmS (v 0) (gnA (v 0) (v 2))]
    (tmSub (v 0) (gnE (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 2)) (qS (v 1) (gnA (v 1) (v 2)))
      (pair (v 0) (v 1) (gnA (v 1) (v 2)) (v 3) (v 4)))
    (v 4) (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_eVarZ : check TT.pres gjJ_eVarZ (gnAuto gjJ_eVarZ) = true := by decide +kernel

def gjJ_eVarS : Judgement := .tmEq
    [Con, Con, Ty emp, Ty emp, TmS (v 1) (gnA (v 1) (v 3)), Sub (v 0) (v 1), TmS (v 0) (gnA (v 0) (v 2))]
    (tmSub (v 0) (gnE (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3))
      (tmSub (gnE (v 1) (v 2)) (v 1) (gnA (v 1) (v 3)) (v 4) (pS (v 1) (gnA (v 1) (v 2))))
      (pair (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6)))
    (tmSub (v 0) (v 1) (gnA (v 1) (v 3)) (v 4) (v 5)) (TmS (v 0) (gnA (v 0) (v 3)))
theorem gjK_eVarS : check TT.pres gjJ_eVarS (gnAuto gjJ_eVarS) = true := by decide +kernel

def gjJ_eComp : Judgement := .tmEq
    [Con, Con, Con, Ty emp, TmS (v 2) (gnA (v 2) (v 3)), Sub (v 0) (v 1), Sub (v 1) (v 2)]
    (tmSub (v 0) (v 1) (gnA (v 1) (v 3)) (tmSub (v 1) (v 2) (gnA (v 2) (v 3)) (v 4) (v 6)) (v 5))
    (tmSub (v 0) (v 2) (gnA (v 2) (v 3)) (v 4) (compS (v 0) (v 1) (v 2) (v 5) (v 6)))
    (TmS (v 0) (gnA (v 0) (v 3)))
theorem gjK_eComp : check TT.pres gjJ_eComp (gnAuto gjJ_eComp) = true := by decide +kernel

def gjJ_eId : Judgement := .tmEq [Con, Ty emp, TmS (v 0) (gnA (v 0) (v 1))]
    (tmSub (v 0) (v 0) (gnA (v 0) (v 1)) (v 2) (idS (v 0))) (v 2) (TmS (v 0) (gnA (v 0) (v 1)))
theorem gjK_eId : check TT.pres gjJ_eId (gnAuto gjJ_eId) = true := by decide +kernel

def gjJ_eTrue : Judgement := .tmEq [Con, Con, Sub (v 0) (v 1)]
    (tmSub (v 0) (v 1) (gnA (v 1) gnB0) (trueTm (v 1)) (v 2)) (trueTm (v 0)) (TmS (v 0) (gnA (v 0) gnB0))
theorem gjK_eTrue : check TT.pres gjJ_eTrue (gnAuto gjJ_eTrue) = true := by decide +kernel

def gjJ_eFalse : Judgement := .tmEq [Con, Con, Sub (v 0) (v 1)]
    (tmSub (v 0) (v 1) (gnA (v 1) gnB0) (falseTm (v 1)) (v 2)) (falseTm (v 0)) (TmS (v 0) (gnA (v 0) gnB0))
theorem gjK_eFalse : check TT.pres gjJ_eFalse (gnAuto gjJ_eFalse) = true := by decide +kernel

def gjJ_eIte : Judgement := .tmEq
    [Con, Con, Ty emp, TmS (v 1) (gnA (v 1) gnB0), TmS (v 1) (gnA (v 1) (v 2)), TmS (v 1) (gnA (v 1) (v 2)),
      Sub (v 0) (v 1)]
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (ifTm (v 1) (gnA (boolE (v 1)) (v 2)) (v 4) (v 5) (v 3)) (v 6))
    (ifTm (v 0) (gnA (boolE (v 0)) (v 2)) (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 4) (v 6))
      (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6)) (tmSub (v 0) (v 1) (gnA (v 1) gnB0) (v 3) (v 6)))
    (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_eIte : check TT.pres gjJ_eIte (gnAuto gjJ_eIte) = true := by decide +kernel

def gjJ_eIfT : Judgement := .tmEq [Con, Ty emp, TmS (v 0) (gnA (v 0) (v 1)), TmS (v 0) (gnA (v 0) (v 1))]
    (ifTm (v 0) (gnA (boolE (v 0)) (v 1)) (v 2) (v 3) (trueTm (v 0))) (v 2) (TmS (v 0) (gnA (v 0) (v 1)))
theorem gjK_eIfT : check TT.pres gjJ_eIfT (gnAuto gjJ_eIfT) = true := by decide +kernel

def gjJ_eIfF : Judgement := .tmEq [Con, Ty emp, TmS (v 0) (gnA (v 0) (v 1)), TmS (v 0) (gnA (v 0) (v 1))]
    (ifTm (v 0) (gnA (boolE (v 0)) (v 1)) (v 2) (v 3) (falseTm (v 0))) (v 3) (TmS (v 0) (gnA (v 0) (v 1)))
theorem gjK_eIfF : check TT.pres gjJ_eIfF (gnAuto gjJ_eIfF) = true := by decide +kernel

def gjJ_etaPrd : Judgement := .tmEq [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2)))]
    (v 3)
    (prTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))
      (fstTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
      (sndTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3)))
    (TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2))))
theorem gjK_etaPrd : check TT.pres gjJ_etaPrd (gnAuto gjJ_etaPrd) = true := by decide +kernel

/-! ## Instances -/

def gjI_eVarZ {h g a s u : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (hs : GnHas s (Sub h g)) (hu : GnHas u (TmS h (gnA h a))) :
    GnEq (tmSub h (gnE g a) (gnA (gnE g a) a) (qS g (gnA g a)) (pair h g (gnA g a) s u)) u
      (TmS h (gnA h a)) :=
  gnInst [h, g, a, s, u] _ gjK_eVarZ trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hs (gnD_cons hu gnD_nil)))))

def gjI_eVarS {h g a b x s u : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g b))) (hs : GnHas s (Sub h g)) (hu : GnHas u (TmS h (gnA h a))) :
    GnEq (tmSub h (gnE g a) (gnA (gnE g a) b) (tmSub (gnE g a) g (gnA g b) x (pS g (gnA g a)))
        (pair h g (gnA g a) s u))
      (tmSub h g (gnA g b) x s) (TmS h (gnA h b)) :=
  gnInst [h, g, a, b, x, s, u] _ gjK_eVarS trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hs (gnD_cons hu
      gnD_nil)))))))

def gjI_eComp {k h g a t s r : Tm} (hk : GnCon k) (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (ht : GnHas t (TmS g (gnA g a))) (hs : GnHas s (Sub k h)) (hr : GnHas r (Sub h g)) :
    GnEq (tmSub k h (gnA h a) (tmSub h g (gnA g a) t r) s) (tmSub k g (gnA g a) t (compS k h g s r))
      (TmS k (gnA k a)) :=
  gnInst [k, h, g, a, t, s, r] _ gjK_eComp trivial
    (gnD_cons hk (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons ht (gnD_cons hs (gnD_cons hr
      gnD_nil)))))))

def gjI_eId {g a t : Tm} (hg : GnCon g) (ha : GnTy0 a) (ht : GnHas t (TmS g (gnA g a))) :
    GnEq (tmSub g g (gnA g a) t (idS g)) t (TmS g (gnA g a)) :=
  gnInst [g, a, t] _ gjK_eId trivial (gnD_cons hg (gnD_cons ha (gnD_cons ht gnD_nil)))

def gjI_eTrue {h g s : Tm} (hh : GnCon h) (hg : GnCon g) (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g gnB0) (trueTm g) s) (trueTm h) (TmS h (gnA h gnB0)) :=
  gnInst [h, g, s] _ gjK_eTrue trivial (gnD_cons hh (gnD_cons hg (gnD_cons hs gnD_nil)))

def gjI_eFalse {h g s : Tm} (hh : GnCon h) (hg : GnCon g) (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g gnB0) (falseTm g) s) (falseTm h) (TmS h (gnA h gnB0)) :=
  gnInst [h, g, s] _ gjK_eFalse trivial (gnD_cons hh (gnD_cons hg (gnD_cons hs gnD_nil)))

def gjI_eIte {h g a b x y s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (hb : GnHas b (TmS g (gnA g gnB0))) (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g a)))
    (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g a) (ifTm g (gnA (boolE g) a) x y b) s)
      (ifTm h (gnA (boolE h) a) (tmSub h g (gnA g a) x s) (tmSub h g (gnA g a) y s)
        (tmSub h g (gnA g gnB0) b s)) (TmS h (gnA h a)) :=
  gnInst [h, g, a, b, x, y, s] _ gjK_eIte trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil)))))))

def gjI_eIfT {g a x y : Tm} (hg : GnCon g) (ha : GnTy0 a) (hx : GnHas x (TmS g (gnA g a)))
    (hy : GnHas y (TmS g (gnA g a))) :
    GnEq (ifTm g (gnA (boolE g) a) x y (trueTm g)) x (TmS g (gnA g a)) :=
  gnInst [g, a, x, y] _ gjK_eIfT trivial (gnD_cons hg (gnD_cons ha (gnD_cons hx (gnD_cons hy gnD_nil))))

def gjI_eIfF {g a x y : Tm} (hg : GnCon g) (ha : GnTy0 a) (hx : GnHas x (TmS g (gnA g a)))
    (hy : GnHas y (TmS g (gnA g a))) :
    GnEq (ifTm g (gnA (boolE g) a) x y (falseTm g)) y (TmS g (gnA g a)) :=
  gnInst [g, a, x, y] _ gjK_eIfF trivial (gnD_cons hg (gnD_cons ha (gnD_cons hx (gnD_cons hy gnD_nil))))

def gjI_etaPrd {g a b t : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) :
    GnEq t (prTm g (gnA g a) (gnA (gnE g a) b) (fstTm g (gnA g a) (gnA (gnE g a) b) t)
        (sndTm g (gnA g a) (gnA (gnE g a) b) t)) (TmS g (gnA g (gnPrd0 a b))) :=
  gnInst [g, a, b, t] _ gjK_etaPrd trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil))))

end Gat
end TreeCalculus
