/-
# The assistant: application under a substitution, over any context

The substitution law of `·` at an arbitrary target `σ : Sub g' g`, the
generalization of round 4's `gnI_eApp` (whose target was `◇`), derived the
same way: the right side is `t[σ]` η-expanded, `(λ (app t))[σ] · u[σ]`, then
`λ ((app t)[σ↑]) · u[σ]`, which normalizes to the left side. In a module of
its own because its kernel check is among the slowest.

* `gjCtx_eApp`, `gjD_eApp`, `gjK_eApp`, **`gjI_eApp`**   **`(t · u)[σ] = t[σ] · u[σ]`**

Not proved here. Nothing about the elaborator; the derivation is checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- The context of the substitution law of application. -/
def gjCtx_eApp : Ctx := [Con, Con, Ty emp, Ty emp, TmS (v 1) (gnA (v 1) (gnArr0 (v 2) (v 3))),
  TmS (v 1) (gnA (v 1) (v 2)), Sub (v 0) (v 1)]
def gjL_eApp : Tm := tmSub (v 0) (v 1) (gnA (v 1) (v 3))
  (aplTm (v 1) (gnA (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3)) (v 4) (v 5)) (v 6)
def gjR_eApp : Tm := aplTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3))
  (tmSub (v 0) (v 1) (gnA (v 1) (gnArr0 (v 2) (v 3))) (v 4) (v 6)) (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6))
def gjJ_eApp : Judgement := .tmEq gjCtx_eApp gjL_eApp gjR_eApp (TmS (v 0) (gnA (v 0) (v 3)))

/-- `(t · u)[σ] = t[σ] · u[σ]`, in three steps given to the elaborator. -/
def gjD_eApp : Deriv :=
  let a := gnA (v 1) (v 2)
  let b := gnA (gnE (v 1) (v 2)) (v 3)
  let aS := tySub (v 0) (v 1) a (v 6)
  let L := liftS (v 0) (v 1) a (v 6)
  let X := aplTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3))
    (tmSub (v 0) (v 1) (gnA (v 1) (gnArr0 (v 2) (v 3))) (lamTm (v 1) a b (appTm (v 1) a b (v 4))) (v 6))
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6))
  let Y := aplTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3))
    (lamTm (v 0) aS (tySub (ext (v 0) aS) (gnE (v 1) (v 2)) b L)
      (tmSub (ext (v 0) aS) (gnE (v 1) (v 2)) b (appTm (v 1) a b (v 4)) L))
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6))
  let T := TmS (v 0) (gnA (v 0) (v 3))
  .symm (.trans X (gnEqD gjCtx_eApp gjR_eApp X T)
    (.trans Y (gnEqD gjCtx_eApp X Y T) (gnNfEqD gjCtx_eApp Y gjL_eApp T)))
theorem gjK_eApp : check TT.pres gjJ_eApp gjD_eApp = true := by decide +kernel

def gjI_eApp {h g a b t u s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnArr0 a b)))) (hu : GnHas u (TmS g (gnA g a)))
    (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g b) (aplTm g (gnA g a) (gnA (gnE g a) b) t u) s)
      (aplTm h (gnA h a) (gnA (gnE h a) b) (tmSub h g (gnA g (gnArr0 a b)) t s)
        (tmSub h g (gnA g a) u s)) (TmS h (gnA h b)) :=
  gnInst [h, g, a, b, t, u, s] _ gjK_eApp trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hu (gnD_cons hs
      gnD_nil)))))))

end Gat
end TreeCalculus
