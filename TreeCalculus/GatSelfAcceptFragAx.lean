/-
# Actual finite dispatch over the original monoid axiom indices

The literal indices three, four and five select the actual local guarded
proof functions. Every other numeric index has an impossible guard.

* **`gsa14FragAxImp`**: one actual proof function for the complete original
  numeric axiom-view dispatch at the fixed global syntax budget.

Not proved here. The completed numeric certificate induction or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragAxImp

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g m a b dp z : Tm}

def gsa14FragAxImp (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b)) :
    gsa14NatImp g (gsa14FragAx (gskAlgT g) (gsa14MonTOKI g m) a b dp)
      (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hk := gskT_L hg hdp
  have hσ := gskT_L hg (gskT_R hg hdp)
  let wf := gsa14NatImpFalse hg (gsa14WordDec_typed hg hm ha hz) (gsa14WordDec_typed hg hm hb hz)
  let w5 := gsa14NatImpGuardIf hg (ginT_eq hg hk (ginT_num hg 5))
    (gsa14FragAssocImp hg hm ha hb hσ hz pA pB) wf
  let w4 := gsa14NatImpGuardIf hg (ginT_eq hg hk (ginT_num hg 4))
    (gsa14FragUnitRImp hg hm ha hb hσ hz pA) w5
  exact gsa14NatImpGuardIf hg (ginT_eq hg hk (ginT_num hg 3))
    (gsa14FragUnitLImp hg hm ha hb hσ hz pA) w4

end
end Gat
end TreeCalculus
