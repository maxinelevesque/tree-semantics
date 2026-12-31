/-
# The assistant: projections under a substitution, over any context

The substitution laws of `fst` and `snd` at an arbitrary target
`σ : Sub g' g`, generalizing round 4's `gnI_eFst` and `gnI_eSnd` (target
`◇`), derived the same way through `t = (fst t, snd t)` read backwards, in
three steps given to the elaborator. In a module of its own so that its
kernel checks run in parallel with the others.

* `gjCtx_proj`, `gjProjSub`, `gjJ_eFst`, **`gjI_eFst`**   **`(fst t)[σ] = fst (t[σ])`**
* `gjJ_eSnd`, **`gjI_eSnd`**      **`(snd t)[σ] = snd (t[σ])`**

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- The context of the substitution laws of the projections. -/
def gjCtx_proj : Ctx := [Con, Con, Ty emp, Ty emp, TmS (v 1) (gnA (v 1) (gnPrd0 (v 2) (v 3))), Sub (v 0) (v 1)]

/-- `(fst t)[σ] = fst (t[σ])` (`fst? = true`) or `(snd t)[σ] = snd (t[σ])`, with the
three-step derivation through `t = (fst t, snd t)`. -/
def gjProjSub (fst? : Bool) : Judgement × Deriv :=
  let a := gnA (v 1) (v 2)
  let b := gnA (gnE (v 1) (v 2)) (v 3)
  let a0 := gnA (v 0) (v 2)
  let b0 := gnA (gnE (v 0) (v 2)) (v 3)
  let PT := gnA (v 1) (gnPrd0 (v 2) (v 3))
  let ft := fstTm (v 1) a b (v 4)
  let st := sndTm (v 1) a b (v 4)
  let proj : Tm → Tm → Tm → Tm → Tm := if fst? then fstTm else sndTm
  let lhs := tmSub (v 0) (v 1) (if fst? then a else gnA (v 1) (v 3)) (proj (v 1) a b (v 4)) (v 5)
  let rhs := proj (v 0) a0 b0 (tmSub (v 0) (v 1) PT (v 4) (v 5))
  let T := TmS (v 0) (gnA (v 0) (if fst? then v 2 else v 3))
  let X := proj (v 0) a0 b0 (tmSub (v 0) (v 1) PT (prTm (v 1) a b ft st) (v 5))
  let aS := tySub (v 0) (v 1) a (v 5)
  let Y := proj (v 0) a0 b0 (prTm (v 0) aS
    (tySub (ext (v 0) aS) (gnE (v 1) (v 2)) b (liftS (v 0) (v 1) a (v 5)))
    (tmSub (v 0) (v 1) a ft (v 5))
    (tmSub (v 0) (v 1) (tySub (v 1) (gnE (v 1) (v 2)) b (sgS (v 1) a ft)) st (v 5)))
  (.tmEq gjCtx_proj lhs rhs T,
   .symm (.trans X (gnEqD gjCtx_proj rhs X T) (.trans Y (gnEqD gjCtx_proj X Y T) (gnNfEqD gjCtx_proj Y lhs T))))

def gjJ_eFst : Judgement := (gjProjSub true).1
theorem gjK_eFst : check TT.pres gjJ_eFst (gjProjSub true).2 = true := by decide +kernel

def gjJ_eSnd : Judgement := (gjProjSub false).1
theorem gjK_eSnd : check TT.pres gjJ_eSnd (gjProjSub false).2 = true := by decide +kernel

def gjI_eFst {h g a b t s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g a) (fstTm g (gnA g a) (gnA (gnE g a) b) t) s)
      (fstTm h (gnA h a) (gnA (gnE h a) b) (tmSub h g (gnA g (gnPrd0 a b)) t s)) (TmS h (gnA h a)) :=
  gnInst [h, g, a, b, t, s] _ gjK_eFst trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs gnD_nil))))))

def gjI_eSnd {h g a b t s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) (hs : GnHas s (Sub h g)) :
    GnEq (tmSub h g (gnA g b) (sndTm g (gnA g a) (gnA (gnE g a) b) t) s)
      (sndTm h (gnA h a) (gnA (gnE h a) b) (tmSub h g (gnA g (gnPrd0 a b)) t s)) (TmS h (gnA h b)) :=
  gnInst [h, g, a, b, t, s] _ gjK_eSnd trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs gnD_nil))))))

end Gat
end TreeCalculus
