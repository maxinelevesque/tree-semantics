/-
# Open zero and successor equations for the actual word recursion

The recursive function acts on an arbitrary open packed input. In particular
its zero stage returns the actual second Cantor projection, and its successor
stage is the literal syntactic decoding step.

* **`gsa14WordFunZeroAp`**: the actual zero-fuel decoding function applied
  to any open input is its suffix projection, by a `giPres` equation.
* **`gsa14WordFunSuccAp`**: the complete actual open successor equation,
  suitable for the internal stability induction.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordStableFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n u : Tm}

/-- Arbitrary open zero-fuel decoder application, with no numeral assumption. -/
theorem gsa14WordFunZeroAp (hg : GinT g Con) (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordFun g (giZero g)) u) (gskRI g u) (TmS g (giNatTy g)) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have hsg := ginT_sgN hg hu
  have er := gsa14NRecZero hg (gsa14WordDecBase_typed hg) (gsa14WordDecStep_typed hg)
  have eb := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_nat hE) (gskT_R hE hq) hu)
    (ginNatSub hg hE hsg)
  exact (gsa14NAplCong hg er (.refl hu) hu).trans
    (eb.trans (gsa14OR hg hE hsg hq (ginS_qN hg hu)))

/-- The actual recursive function's open successor equation, before pairing an input. -/
theorem gsa14WordFunSuccAp (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordFun g (giSucc g n)) u)
      (gsa14WordStepA (gskAlgT g) (gskIfN g) (ginDblI g) (giSucc g)
        (gskApN g (gsa14WordFun g n)) u) (TmS g (giNatTy g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gskT_H hg
  have hF := gsa14WordFun_typed hg hn
  have hStep := gsa14WordDecStep_typed hg
  let τ := pair g (giNE g) (gskNN (giNE g)) (giSgN g n) (gsa14WordFun g n)
  have hτ : GinT τ (Sub g (gskH g)) :=
    ginT_pair hg (ginT_NE hg) (gskT_NN (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (gskNNSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gsa14NLLT hg hg hId
  have eSub := ginConvEq hg (gslCongTmSub hg hH (gskT_NN hH) hτ (gsa14WordDecStepSub hg hg hId))
    (gskNNSub hg hH hτ)
  have eAt := (gsa14NComp2 hg hH hH hτ hLL hStep).symm.trans eSub
  have e1 := (gsa14NRecSucc hg (gsa14WordDecBase_typed hg) hStep hn).trans eAt.symm
  exact (gsa14NAplCong hg e1 (.refl hu) hu).trans (gsa14WordDecAt hg hg hId hn hF hu)

end
end Gat
end TreeCalculus
