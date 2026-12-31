/-
# Actual zero-fuel base of the internal word-stability induction

The syntax recognizer is false at zero fuel, so the stability implication
has an actual `J` proof from its impossible premise. The input is universally
quantified inside the theory, rather than fixed to an external numeral.

* **`gsa14WordStableBase`**: an explicit internal proof of the complete
  zero-fuel stability motive, for every packed original-code/suffix input.
* **`gsa14WordStableIH`**: actual application of the internal universally
  quantified induction hypothesis at an arbitrary open packed input.

Not proved here. The successor proof or the completed internal stability
term, or soundness of accepted numeric fragment certificates.
-/
import TreeCalculus.GatSelfAcceptWordMul

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n u h : Tm}

def gsa14WordStableIH (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hh : GinT h (TmS g (gsa14WordStableAll g n))) (hu : GinT u (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14MonTOKI g n (gskLI g u))
      (gskApN g (gsa14WordFun g (giSucc g n)) u) (gskApN g (gsa14WordFun g n) u) :=
  ⟨gsa14MonTOK_typed hg hn (gskT_L hg hu),
    gskT_apN hg (gsa14WordFun_typed hg (ginT_succ hg hn)) hu,
    gskT_apN hg (gsa14WordFun_typed hg hn) hu,
    gseApl gsa14WordStableCore g n h u, gseApPi gsa14WordStableCore_fam hg hn hh hu⟩

def gsa14WordStableZero (hg : GinT g Con) (hu : GinT u (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14MonTOKI g (giZero g) (gskLI g u))
      (gskApN g (gsa14WordFun g (giSucc g (giZero g))) u)
      (gskApN g (gsa14WordFun g (giZero g)) u) := by
  have hA := gskT_apN hg (gsa14WordFun_typed hg (ginT_succ hg (ginT_zero hg))) hu
  have hB := gskT_apN hg (gsa14WordFun_typed hg (ginT_zero hg)) hu
  exact gsa14NatImpConvert hg (gsa14NatImpFalse hg hA hB)
    (gsa14MonTOK_typed hg (ginT_zero hg) (gskT_L hg hu)) hA hB
    (gsa14MonTOKZero hg (gskT_L hg hu)).symm (.refl hA) (.refl hB)

/-- The returned datum contains one actual lambda, quantified over every packed input. -/
def gsa14WordStableBase (hg : GinT g Con) :
    { t : Tm // GinT t (TmS g (gsa14WordStableAll g (giZero g))) } := by
  have hE := ginT_NE hg
  have hN := ginT_nat hg
  have hq := ginT_qN hg
  have hnW := gseT_WN hg (ginT_zero hg)
  have w := gsa14WordStableZero hE hq
  have ez := (gseWkZero hg hN (.refl (ginT_zero hg))).symm
  have ec := gsa14WordStableCore_fam.cong hE (ginT_zero hE) hq ez (.refl hq)
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsa14WordStableCore (giNE g) (gseWN g (giZero g)) (qS g (giNatTy g))) w.term, ?_⟩
  exact ginT_lam hg hN (gsa14WordStableCore_fam.ty hE hnW hq) (ginConv hE w.typed ec)

end
end Gat
end TreeCalculus
