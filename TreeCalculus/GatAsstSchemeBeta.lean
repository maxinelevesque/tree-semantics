/-
# The assistant: β and η for functions, projections of pairs, over any context

Schemes of `GatAsstScheme`'s kind, in a module of their own so that their
kernel checks run in parallel with the others.

* `gjI_eBeta`     **`(λ t)[σ] · u = t[⟨σ, u⟩]`**, β at an arbitrary target
* `gjI_eFstPair`, `gjI_eSndPair`   `fst ((x, y)[σ]) = x[σ]`, `snd ((x, y)[σ]) = y[σ]`
* `gjD_etaArr`, **`gjI_etaArr`**   **`t = λ (t[p] · q)`**, η for functions over any context.
  The rewriting system cannot use η backwards, so three steps are given and
  the elaborator proves each: `t[p]` is η-expanded under the `λ` to
  `(λ (app t))[p]`, the substitution is pushed under the inner `λ`, and the
  result normalizes to `t`.

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

def gjJ_eBeta : Judgement := .tmEq
    [Con, Con, Ty emp, Ty emp, TmS (gnE (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3)), Sub (v 0) (v 1),
      TmS (v 0) (gnA (v 0) (v 2))]
    (aplTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3))
      (tmSub (v 0) (v 1) (gnA (v 1) (gnArr0 (v 2) (v 3)))
        (lamTm (v 1) (gnA (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3)) (v 4)) (v 5)) (v 6))
    (tmSub (v 0) (gnE (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3)) (v 4)
      (pair (v 0) (v 1) (gnA (v 1) (v 2)) (v 5) (v 6)))
    (TmS (v 0) (gnA (v 0) (v 3)))
theorem gjK_eBeta : check TT.pres gjJ_eBeta (gnAuto gjJ_eBeta) = true := by decide +kernel

/-- The context of the projection laws. -/
def gjCtx_pr : Ctx := [Con, Con, Ty emp, Ty emp, TmS (v 1) (gnA (v 1) (v 2)), TmS (v 1) (gnA (v 1) (v 3)),
  Sub (v 0) (v 1)]
def gjPrSub : Tm := tmSub (v 0) (v 1) (gnA (v 1) (gnPrd0 (v 2) (v 3)))
  (prTm (v 1) (gnA (v 1) (v 2)) (gnA (gnE (v 1) (v 2)) (v 3)) (v 4) (v 5)) (v 6)

def gjJ_eFstPair : Judgement := .tmEq gjCtx_pr
    (fstTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3)) gjPrSub)
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 4) (v 6)) (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_eFstPair : check TT.pres gjJ_eFstPair (gnAuto gjJ_eFstPair) = true := by decide +kernel

def gjJ_eSndPair : Judgement := .tmEq gjCtx_pr
    (sndTm (v 0) (gnA (v 0) (v 2)) (gnA (gnE (v 0) (v 2)) (v 3)) gjPrSub)
    (tmSub (v 0) (v 1) (gnA (v 1) (v 3)) (v 5) (v 6)) (TmS (v 0) (gnA (v 0) (v 3)))
theorem gjK_eSndPair : check TT.pres gjJ_eSndPair (gnAuto gjJ_eSndPair) = true := by decide +kernel

/-- The context of η for functions: `g : Con, a b : Ty ◇, t : Tm g (a ⇒ b)[ε]`. -/
def gjCtx_eta : Ctx := [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2)))]

/-- `λ (t[p] · q)`, the η-expansion of `t`, with the annotations of the translation. -/
def gjEtaR : Tm :=
  let G := v 0
  let A := gnA G (v 1)
  let B := gnA (gnE G (v 1)) (v 2)
  let E := gnE G (v 1)
  lamTm G A B (aplTm E (gnA E (v 1)) (gnA (gnE E (v 1)) (v 2))
    (tmSub E G (gnA G (gnArr0 (v 1) (v 2))) (v 3) (pS G A)) (qS G A))

def gjJ_etaArr : Judgement := .tmEq gjCtx_eta (v 3) gjEtaR (TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))))

/-- `t = λ (t[p] · q)`: `λ (t[p] · q) = λ ((λ (app t))[p] · q)` (η read backwards
inside), `= λ ((λ ((app t)[p↑])) · q)` (substitution under `λ`), and that
normalizes to `t`. -/
def gjD_etaArr : Deriv :=
  let G := v 0
  let A := gnA G (v 1)
  let B := gnA (gnE G (v 1)) (v 2)
  let E := gnE G (v 1)
  let P := pS G A
  let T := TmS G (gnA G (gnArr0 (v 1) (v 2)))
  let mk : Tm → Tm := fun f => lamTm G A B (aplTm E (gnA E (v 1)) (gnA (gnE E (v 1)) (v 2)) f (qS G A))
  let X1 := mk (tmSub E G (gnA G (gnArr0 (v 1) (v 2))) (lamTm G A B (appTm G A B (v 3))) P)
  let AS := tySub E G A P
  let X2 := mk (lamTm E AS (tySub (ext E AS) E B (liftS E G A P))
    (tmSub (ext E AS) E B (appTm G A B (v 3)) (liftS E G A P)))
  .symm (.trans X1 (gnEqD gjCtx_eta gjEtaR X1 T)
    (.trans X2 (gnEqD gjCtx_eta X1 X2 T) (gnNfEqD gjCtx_eta X2 (v 3) T)))
theorem gjK_etaArr : check TT.pres gjJ_etaArr gjD_etaArr = true := by decide +kernel

/-! ## Instances -/

def gjI_eBeta {h g a b t s u : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS (gnE g a) (gnA (gnE g a) b))) (hs : GnHas s (Sub h g))
    (hu : GnHas u (TmS h (gnA h a))) :
    GnEq (aplTm h (gnA h a) (gnA (gnE h a) b)
        (tmSub h g (gnA g (gnArr0 a b)) (lamTm g (gnA g a) (gnA (gnE g a) b) t) s) u)
      (tmSub h (gnE g a) (gnA (gnE g a) b) t (pair h g (gnA g a) s u)) (TmS h (gnA h b)) :=
  gnInst [h, g, a, b, t, s, u] _ gjK_eBeta trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs (gnD_cons hu
      gnD_nil)))))))

def gjI_eFstPair {h g a b x y s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g b))) (hs : GnHas s (Sub h g)) :
    GnEq (fstTm h (gnA h a) (gnA (gnE h a) b)
        (tmSub h g (gnA g (gnPrd0 a b)) (prTm g (gnA g a) (gnA (gnE g a) b) x y) s))
      (tmSub h g (gnA g a) x s) (TmS h (gnA h a)) :=
  gnInst [h, g, a, b, x, y, s] _ gjK_eFstPair trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil)))))))

def gjI_eSndPair {h g a b x y s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g b))) (hs : GnHas s (Sub h g)) :
    GnEq (sndTm h (gnA h a) (gnA (gnE h a) b)
        (tmSub h g (gnA g (gnPrd0 a b)) (prTm g (gnA g a) (gnA (gnE g a) b) x y) s))
      (tmSub h g (gnA g b) y s) (TmS h (gnA h b)) :=
  gnInst [h, g, a, b, x, y, s] _ gjK_eSndPair trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil)))))))

def gjI_etaArr {g a b t : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnArr0 a b)))) :
    GnEq t (lamTm g (gnA g a) (gnA (gnE g a) b)
        (aplTm (gnE g a) (gnA (gnE g a) a) (gnA (gnE (gnE g a) a) b)
          (tmSub (gnE g a) g (gnA g (gnArr0 a b)) t (pS g (gnA g a))) (qS g (gnA g a))))
      (TmS g (gnA g (gnArr0 a b))) :=
  gnInst [g, a, b, t] _ gjK_etaArr trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil))))

end Gat
end TreeCalculus
