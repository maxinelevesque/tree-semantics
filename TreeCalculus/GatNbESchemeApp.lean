/-
# Deciding equality in the type theory: β and application under a substitution

Two schemes of `GatNbEScheme`'s kind, in a module of their own because their
kernel checks are the slowest (the elaborator normalizes large terms in the
kernel); a separate module is built in parallel with the others.

* `gnJ_eBeta`, `gnK_eBeta`, **`gnI_eBeta`**   **`(λ t)[s] · u = t[⟨s, u⟩]`** over `◇`
* `gnJ_eApp`, `gnD_eApp`, `gnK_eApp`, **`gnI_eApp`**   **`(t · u)[s] = t[s] · u[s]`**, through
                                  `t[s]` η-expanded

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

def gnJ_eBeta : Judgement := .tmEq
    [Con, Ty emp, Ty emp, TmS (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)), Sub emp (v 0),
      TmS emp (gnA emp (v 1))]
    (aplTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2))
      (tmSub emp (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2)))
        (lamTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3)) (v 4)) (v 5))
    (tmSub emp (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3)
      (pair emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5)))
    (TmS emp (gnA emp (v 2)))
theorem gnK_eBeta : check TT.pres gnJ_eBeta (gnAuto gnJ_eBeta) = true := by decide +kernel

/-- The context of the substitution law of application. -/
def gnCtx_eApp : Ctx := [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))),
  TmS (v 0) (gnA (v 0) (v 1)), Sub emp (v 0)]
def gnL_eApp : Tm := tmSub emp (v 0) (gnA (v 0) (v 2))
  (aplTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4)) (v 5)
def gnR_eApp : Tm := aplTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2))
  (tmSub emp (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))) (v 3) (v 5)) (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5))
def gnJ_eApp : Judgement := .tmEq gnCtx_eApp gnL_eApp gnR_eApp (TmS emp (gnA emp (v 2)))

/-- `(t · u)[s] = t[s] · u[s]`: the right side is `t[s]` η-expanded,
`(λ (app t))[s] · u[s]`, then `λ ((app t)[s↑]) · u[s]`, which normalizes to the
left side. -/
def gnD_eApp : Deriv :=
  let a := gnA (v 0) (v 1)
  let b := gnA (gnE (v 0) (v 1)) (v 2)
  let aS := tySub emp (v 0) a (v 5)
  let L := liftS emp (v 0) a (v 5)
  let X := aplTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2))
    (tmSub emp (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))) (lamTm (v 0) a b (appTm (v 0) a b (v 3))) (v 5))
    (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5))
  let Y := aplTm emp (gnA emp (v 1)) (gnA (gnE emp (v 1)) (v 2))
    (lamTm emp aS (tySub (ext emp aS) (gnE (v 0) (v 1)) b L)
      (tmSub (ext emp aS) (gnE (v 0) (v 1)) b (appTm (v 0) a b (v 3)) L))
    (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5))
  let T := TmS emp (gnA emp (v 2))
  .symm (.trans X (gnEqD gnCtx_eApp gnR_eApp X T)
    (.trans Y (gnEqD gnCtx_eApp X Y T) (gnNfEqD gnCtx_eApp Y gnL_eApp T)))
theorem gnK_eApp : check TT.pres gnJ_eApp gnD_eApp = true := by decide +kernel

/-! ## Instances -/

def gnI_eBeta {g a b t s u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS (gnE g a) (gnA (gnE g a) b))) (hs : GnHas s (Sub emp g))
    (hu : GnHas u (TmS emp (gnA emp a))) :
    GnEq (aplTm emp (gnA emp a) (gnA (gnE emp a) b)
        (tmSub emp g (gnA g (gnArr0 a b)) (lamTm g (gnA g a) (gnA (gnE g a) b) t) s) u)
      (tmSub emp (gnE g a) (gnA (gnE g a) b) t (pair emp g (gnA g a) s u)) (TmS emp (gnA emp b)) :=
  gnInst [g, a, b, t, s, u] _ gnK_eBeta trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs (gnD_cons hu
      gnD_nil))))))

def gnI_eApp {g a b t u s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnArr0 a b)))) (hu : GnHas u (TmS g (gnA g a)))
    (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g b) (aplTm g (gnA g a) (gnA (gnE g a) b) t u) s)
      (aplTm emp (gnA emp a) (gnA (gnE emp a) b) (tmSub emp g (gnA g (gnArr0 a b)) t s)
        (tmSub emp g (gnA g a) u s)) (TmS emp (gnA emp b)) :=
  gnInst [g, a, b, t, u, s] _ gnK_eApp trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hu (gnD_cons hs
      gnD_nil))))))

end Gat
end TreeCalculus
