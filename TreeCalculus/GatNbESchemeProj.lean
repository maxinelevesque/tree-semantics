/-
# Deciding equality in the type theory: projections under a substitution

The substitution laws of `fst` and `snd`, which are not axioms of `TT.pres`:
each is derived through `t = (fst t, snd t)` read backwards, in three steps
given to the elaborator. In a module of their own so that their kernel checks
run in parallel with the others.

* `gnCtx_proj`, `gnProjSub`, `gnJ_eFst`, **`gnI_eFst`**   **`(fst t)[s] = fst (t[s])`**
* `gnJ_eSnd`, **`gnI_eSnd`**      **`(snd t)[s] = snd (t[s])`**

Not proved here. Nothing about the elaborator; the derivations are checked.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- The context of the substitution laws of the projections. -/
def gnCtx_proj : Ctx := [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2))), Sub emp (v 0)]

/-- `(fst t)[s] = fst (t[s])` (`fst? = true`) or `(snd t)[s] = snd (t[s])`, with the
three-step derivation through `t = (fst t, snd t)`. -/
def gnProjSub (fst? : Bool) : Judgement × Deriv :=
  let a := gnA (v 0) (v 1)
  let b := gnA (gnE (v 0) (v 1)) (v 2)
  let a0 := gnA emp (v 1)
  let b0 := gnA (gnE emp (v 1)) (v 2)
  let PT := gnA (v 0) (gnPrd0 (v 1) (v 2))
  let ft := fstTm (v 0) a b (v 3)
  let st := sndTm (v 0) a b (v 3)
  let proj : Tm → Tm → Tm → Tm → Tm := if fst? then fstTm else sndTm
  let lhs := tmSub emp (v 0) (if fst? then a else gnA (v 0) (v 2)) (proj (v 0) a b (v 3)) (v 4)
  let rhs := proj emp a0 b0 (tmSub emp (v 0) PT (v 3) (v 4))
  let T := TmS emp (gnA emp (if fst? then v 1 else v 2))
  let X := proj emp a0 b0 (tmSub emp (v 0) PT (prTm (v 0) a b ft st) (v 4))
  let aS := tySub emp (v 0) a (v 4)
  let Y := proj emp a0 b0 (prTm emp aS (tySub (ext emp aS) (gnE (v 0) (v 1)) b (liftS emp (v 0) a (v 4)))
    (tmSub emp (v 0) a ft (v 4)) (tmSub emp (v 0) (tySub (v 0) (gnE (v 0) (v 1)) b (sgS (v 0) a ft)) st (v 4)))
  (.tmEq gnCtx_proj lhs rhs T,
   .symm (.trans X (gnEqD gnCtx_proj rhs X T) (.trans Y (gnEqD gnCtx_proj X Y T) (gnNfEqD gnCtx_proj Y lhs T))))

def gnJ_eFst : Judgement := (gnProjSub true).1
theorem gnK_eFst : check TT.pres gnJ_eFst (gnProjSub true).2 = true := by decide +kernel

def gnJ_eSnd : Judgement := (gnProjSub false).1
theorem gnK_eSnd : check TT.pres gnJ_eSnd (gnProjSub false).2 = true := by decide +kernel

/-! ## Instances -/

def gnI_eFst {g a b t s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g a) (fstTm g (gnA g a) (gnA (gnE g a) b) t) s)
      (fstTm emp (gnA emp a) (gnA (gnE emp a) b) (tmSub emp g (gnA g (gnPrd0 a b)) t s))
      (TmS emp (gnA emp a)) :=
  gnInst [g, a, b, t, s] _ gnK_eFst trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs gnD_nil)))))

def gnI_eSnd {g a b t s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g b) (sndTm g (gnA g a) (gnA (gnE g a) b) t) s)
      (sndTm emp (gnA emp a) (gnA (gnE emp a) b) (tmSub emp g (gnA g (gnPrd0 a b)) t s))
      (TmS emp (gnA emp b)) :=
  gnInst [g, a, b, t, s] _ gnK_eSnd trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hs gnD_nil)))))

end Gat
end TreeCalculus
