/-
# Actual syntax-guarded successor step of internal word stability

The proof splits the literal decoder's shared Boolean guards. Malformed
syntax branches use false elimination; valid multiplication uses both
recognized children and the actual internal induction hypothesis at every
required suffix.

* **`gsa14WordStableStepCore`**: from the actual universal internal IH,
  construct one actual proof function for the successor stability motive
  on an arbitrary open packed input.

Not proved here. The closed internal induction term or numeric fragment
certificate soundness.
-/
import TreeCalculus.GatSelfAcceptWordStableMul
import TreeCalculus.GatSelfAcceptWordStableEq

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n u h : Tm}

/-- Every syntax branch is assembled as an actual identity proof function. -/
def gsa14WordStableStepCore (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hu : GinT u (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14WordStableAll g n))) :
    gsa14NatImp g (gsa14MonTOKI g (giSucc g n) (gskLI g u))
      (gskApN g (gsa14WordFun g (giSucc g (giSucc g n))) u)
      (gskApN g (gsa14WordFun g (giSucc g n)) u) := by
  have ht := gskT_L hg hu
  have hz := gskT_R hg hu
  have hhalf := gskT_half hg ht
  have hop := gskT_L hg hhalf
  have hargs := gskT_R hg hhalf
  have htl := ginT_tl hg hargs
  have httl := ginT_tl hg htl
  have ha := ginT_hd hg hargs
  have hb := ginT_hd hg htl
  have wM := gsa14WordStableMul hg hn ha hb hz hh
  have wFalse := gsa14NatImpFalse hg wM.left wM.right
  have wArity := gsa14NatImpGuardIf hg (ginT_isZero hg httl) wM wFalse
  have wTail := gsa14NatImpGuardIf hg (ginT_isZero hg htl) wFalse wArity
  have wArgs := gsa14NatImpGuardIf hg (ginT_isZero hg hargs) wFalse wTail
  have wOp := gsa14NatImpGuardIf hg (ginT_eq hg hop (ginT_num hg 2)) wArgs wFalse
  have wUnit := gsa14NatImpRefl hg (ginT_isZero hg hargs) hz
  have wOdd := gsa14NatImpIf hg (ginT_eq hg hop (ginT_num hg 1)) wUnit wOp
  have hVarGuard := gskT_ifB hg (ginT_eq hg ht (ginT_num hg 0))
    (ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)) (ginT_eq hg ht (ginT_num hg 2))
  have hVarAct := gskT_ifN hg (ginT_eq hg ht (ginT_num hg 0)) (ginT_dbl hg hz)
    (ginT_succ hg (ginT_dbl hg hz))
  have wVar := gsa14NatImpRefl hg hVarGuard hVarAct
  have wTop := gsa14NatImpIf hg (ginT_odd hg ht) wOdd wVar
  have eP := gsa14MonTOKSucc hg hn ht
  have eA := gsa14WordFunSuccAp hg (ginT_succ hg hn) hu
  have eB := gsa14WordFunSuccAp hg hn hu
  exact gsa14NatImpConvert hg wTop
    (gsa14MonTOK_typed hg (ginT_succ hg hn) ht)
    (gskT_apN hg (gsa14WordFun_typed hg (ginT_succ hg (ginT_succ hg hn))) hu)
    (gskT_apN hg (gsa14WordFun_typed hg (ginT_succ hg hn)) hu)
    eP.symm eA.symm eB.symm

/-- One actual natural-number lambda quantifies the successor proof over every input. -/
def gsa14WordStableStepAll (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hh : GinT h (TmS g (gsa14WordStableAll g n))) :
    { t : Tm // GinT t (TmS g (gsa14WordStableAll g (giSucc g n))) } := by
  have hE := ginT_NE hg
  have hN := ginT_nat hg
  have hp := ginT_p hg hN
  have hnW := gseT_WN hg hn
  have hq := ginT_qN hg
  have hIH := gseT_wkF gsa14WordStableAll_fam hg hN hn hh
  have w := gsa14WordStableStepCore hE hnW hq hIH
  have eS := (ginSuccSub hE hg hn hp).symm
  have ec := gsa14WordStableCore_fam.cong hE (ginT_succ hE hnW) hq eS (.refl hq)
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsa14WordStableCore (giNE g) (gseWN g (giSucc g n)) (qS g (giNatTy g))) w.term, ?_⟩
  exact ginT_lam hg hN
    (gsa14WordStableCore_fam.ty hE (gseT_WN hg (ginT_succ hg hn)) hq) (ginConv hE w.typed ec)

end
end Gat
end TreeCalculus
