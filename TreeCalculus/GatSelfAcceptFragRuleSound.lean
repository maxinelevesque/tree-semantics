/-
# Actual finite soundness dispatch for the restricted original rule tags

The five permitted equation tags select reflexivity, symmetry,
transitivity, multiplication congruence and the original monoid axioms.
Recursive proofs come from the actual universal internal certificate IH.

* **`gsa14FragRuleImp`**: one actual proof function for the complete finite
  original numeric equation-rule dispatch, at fixed global syntax fuel.

Not proved here. The common judgement guards, the completed certificate
recursor, or arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragAx
import TreeCalculus.GatSelfAcceptFragMulImp
import TreeCalculus.GatSelfAcceptWordImpCalc

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m a b dt dp z h : Tm}

def gsa14FragRuleImp (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hdt : GinT dt (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (hh : GinT h (TmS g (gsa14FragSoundAll g n)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b)) :
    gsa14NatImp g (gsa14FragRule (gskAlgT g) (gsa14MonTOKI g m) (gsa14FragValidI g n m) a b dt dp)
      (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hc := gskT_L hg hdp
  have hd1 := gskT_L hg (gskT_R hg hdp)
  have hd2 := gskT_R hg (gskT_R hg hdp)
  let w6 := gsa14WordEqGuard hg hm ha hb hz
  let w7 := gsa14NatImpSymm hg (gsa14FragIHProblem hg hn hm hb ha hdp hz hh)
  let w8 := gsa14NatImpSeq hg (gsa14FragIHProblem hg hn hm ha hc hd1 hz hh)
    (gsa14FragIHProblem hg hn hm hc hb hd2 hz hh)
  let w10 := gsa14FragMulImp hg hn hm ha hb hdp hz hh pA pB
  let w11 := gsa14FragAxImp hg hm ha hb hdp hz pA pB
  let wf := gsa14NatImpFalse hg (gsa14WordDec_typed hg hm ha hz) (gsa14WordDec_typed hg hm hb hz)
  let r11 := gsa14NatImpGuardIf hg (ginT_eq hg hdt (ginT_num hg 11)) w11 wf
  let r10 := gsa14NatImpGuardIf hg (ginT_eq hg hdt (ginT_num hg 10)) w10 r11
  let r8 := gsa14NatImpGuardIf hg (ginT_eq hg hdt (ginT_num hg 8)) w8 r10
  let r7 := gsa14NatImpGuardIf hg (ginT_eq hg hdt (ginT_num hg 7)) w7 r8
  exact gsa14NatImpGuardIf hg (ginT_eq hg hdt (ginT_num hg 6)) w6 r7

end
end Gat
end TreeCalculus
