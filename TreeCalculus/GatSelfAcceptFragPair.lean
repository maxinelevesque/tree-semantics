/-
# Internal endpoint identities for an original coded equation problem

All Cantor-pair projections below use actual internal `J` identity proofs.
The original-code endpoint selectors are never declared judgementally equal
to the input fields.

* **`gsa14FragProblemLeft`**, **`gsa14FragProblemRight`**: actual identity
  proofs that the original problem's parsed endpoints are its input codes.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragFields
import TreeCalculus.GatSelfAcceptWordAllLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g a b d : Tm}

def gsa14NatEqL (hg : GinT g Con) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gskLI g a) (gskLI g b) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OL hg hE (ginT_sgN hg hx) hq (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (gskT_L hE hq) w)
    (gskT_L hg w.left) (gskT_L hg w.right) (eAt w.left) (eAt w.right)

def gsa14NatEqR (hg : GinT g Con) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gskRI g a) (gskRI g b) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OR hg hE (ginT_sgN hg hx) hq (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (gskT_R hE hq) w)
    (gskT_R hg w.left) (gskT_R hg w.right) (eAt w.left) (eAt w.right)

theorem gsa14FragProblem_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    GinT (gsa14FragProblem (gskAlgT g) a b d) (TmS g (giNatTy g)) :=
  gskT_pair hg (gskT_pair hg (ginT_num hg 3)
    (gskT_pair hg (ginT_num hg (ginCodeCtx gsa14MonCtx2))
      (gskT_pair hg ha (gskT_pair hg hb (ginT_num hg (ginCodeSrt Examples.Mon.M)))))) hd

/-- The two trailing equation fields are reached by actual projection identities. -/
def gsa14FragProblemTail (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g
      (gskRI g (gskRI g (gskLI g (gsa14FragProblem (gskAlgT g) a b d))))
      (gskPairI g a (gskPairI g b (giNum g (ginCodeSrt Examples.Mon.M)))) := by
  have hM := ginT_num hg (ginCodeSrt Examples.Mon.M)
  have hB := gskT_pair hg hb hM
  have hA := gskT_pair hg ha hB
  have hC := ginT_num hg (ginCodeCtx gsa14MonCtx2)
  have hP := gskT_pair hg hC hA
  have h3 := ginT_num hg 3
  have hJ := gskT_pair hg h3 hP
  let e0 := gsa14NatEqPairL hg hJ hd
  let e1 := gsa14NatEqTrans hg (gsa14NatEqR hg e0) (gsa14NatEqPairR hg h3 hP)
  exact gsa14NatEqTrans hg (gsa14NatEqR hg e1) (gsa14NatEqPairR hg hC hA)

def gsa14FragProblemLeft (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14FragEqLeft (gskAlgT g) (gsa14FragProblem (gskAlgT g) a b d)) a :=
  gsa14NatEqTrans hg (gsa14NatEqL hg (gsa14FragProblemTail hg ha hb hd))
    (gsa14NatEqPairL hg ha (gskT_pair hg hb (ginT_num hg (ginCodeSrt Examples.Mon.M))))

def gsa14FragProblemRight (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14FragEqRight (gskAlgT g) (gsa14FragProblem (gskAlgT g) a b d)) b :=
  gsa14NatEqTrans hg
    (gsa14NatEqL hg (gsa14NatEqTrans hg (gsa14NatEqR hg (gsa14FragProblemTail hg ha hb hd))
      (gsa14NatEqPairR hg ha (gskT_pair hg hb (ginT_num hg (ginCodeSrt Examples.Mon.M))))))
    (gsa14NatEqPairL hg hb (ginT_num hg (ginCodeSrt Examples.Mon.M)))

end
end Gat
end TreeCalculus
