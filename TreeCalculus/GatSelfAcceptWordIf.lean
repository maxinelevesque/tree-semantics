/-
# Actual dependent Boolean cases for numeric word identities

The same open guard selects the syntactic premise and both numeric
endpoints. The proof is the actual dependent Boolean eliminator, with its
substitution equations derived before applying it.

* **`gsa14NatImpIf`** combines two actual syntax-guard implication functions
  into one function for the selected syntax and numeric branches.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14NatIfM (g pT pF aT aF bT bF : Tm) : Tm :=
  let E := Examples.TT.boolE g
  let A := ginBo g
  let q := qS g A
  gsa14NatImpF E (gskIfB E q (gseWkB g A pT) (gseWkB g A pF))
    (gskIfN E q (gseWkN g A aT) (gseWkN g A aF))
    (gskIfN E q (gseWkN g A bT) (gseWkN g A bF))

section
variable {g pT pF aT aF bT bF q : Tm}

theorem gsa14NatIfM_typed (hg : GinT g Con) (hpT : GinT pT (TmS g (ginBo g)))
    (hpF : GinT pF (TmS g (ginBo g))) (haT : GinT aT (TmS g (giNatTy g)))
    (haF : GinT aF (TmS g (giNatTy g))) (hbT : GinT bT (TmS g (giNatTy g)))
    (hbF : GinT bF (TmS g (giNatTy g))) :
    GinT (gsa14NatIfM g pT pF aT aF bT bF) (Ty (Examples.TT.boolE g)) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hq := ginT_qB hg
  exact gsa14NatImpF_typed hE
    (gskT_ifB hE hq (gseT_wkB hg hB hpT) (gseT_wkB hg hB hpF))
    (gskT_ifN hE hq (gseT_wkN hg hB haT) (gseT_wkN hg hB haF))
    (gskT_ifN hE hq (gseT_wkN hg hB hbT) (gseT_wkN hg hB hbF))

theorem gsa14NatIfM_at (hg : GinT g Con) (hpT : GinT pT (TmS g (ginBo g)))
    (hpF : GinT pF (TmS g (ginBo g))) (haT : GinT aT (TmS g (giNatTy g)))
    (haF : GinT aF (TmS g (giNatTy g))) (hbT : GinT bT (TmS g (giNatTy g)))
    (hbF : GinT bF (TmS g (giNatTy g))) (hq : GinT q (TmS g (ginBo g))) :
    GinE (tySub g (Examples.TT.boolE g) (gsa14NatIfM g pT pF aT aF bT bF) (Examples.TT.sgB g q))
      (gsa14NatImpF g (gskIfB g q pT pF) (gskIfN g q aT aF) (gskIfN g q bT bF)) (Ty g) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hq
  have hQ := ginT_qB hg
  have eP := (gslS_ifSub hg hE hs (gseT_wkB hg hB hpT) (gseT_wkB hg hB hpF) hQ).trans
    (gslCongIf hg (gseS_wkSgB hg hB hpT hq) (gseS_wkSgB hg hB hpF hq)
      (gseS_qB hg hq) (gslT_subB hg hE hs hQ))
  have eN {a b : Tm} (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g))) :
      GinE (gsa14SN g (Examples.TT.boolE g) (Examples.TT.sgB g q)
        (gskIfN (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkN g (ginBo g) a) (gseWkN g (ginBo g) b)))
        (gskIfN g q a b) (TmS g (giNatTy g)) :=
    gsa14OIfN hg hE hs (gseT_wkN hg hB ha) (gseT_wkN hg hB hb) hQ
      (gseS_wkSgN hg hB ha hq) (gseS_wkSgN hg hB hb hq) (gseS_qB hg hq)
  exact (gsa14NatImpF_sub hg hE hs
    (gskT_ifB hE hQ (gseT_wkB hg hB hpT) (gseT_wkB hg hB hpF))
    (gskT_ifN hE hQ (gseT_wkN hg hB haT) (gseT_wkN hg hB haF))
    (gskT_ifN hE hQ (gseT_wkN hg hB hbT) (gseT_wkN hg hB hbF))).trans
      (gsa14NatImpF_cong hg eP (eN haT haF) (eN hbT hbF))

/-- Dependent Boolean elimination retains an explicit actual implication term. -/
def gsa14NatImpIf (hg : GinT g Con) (hq : GinT q (TmS g (ginBo g)))
    (wT : gsa14NatImp g pT aT bT) (wF : gsa14NatImp g pF aF bF) :
    gsa14NatImp g (gskIfB g q pT pF) (gskIfN g q aT aF) (gskIfN g q bT bF) := by
  have hM := gsa14NatIfM_typed hg wT.guard wF.guard wT.left wF.left wT.right wF.right
  have eT := (gsa14NatIfM_at hg wT.guard wF.guard wT.left wF.left wT.right wF.right (ginT_true hg)).trans
    (gsa14NatImpF_cong hg (gseS_ifTrueB hg wT.guard wF.guard)
      (gseS_ifTrueN hg wT.left wF.left) (gseS_ifTrueN hg wT.right wF.right))
  have eF := (gsa14NatIfM_at hg wT.guard wF.guard wT.left wF.left wT.right wF.right (ginT_false hg)).trans
    (gsa14NatImpF_cong hg (gslS_ifFalse hg wT.guard wF.guard)
      (gseS_ifFalseN hg wT.left wF.left) (gseS_ifFalseN hg wT.right wF.right))
  exact ⟨gskT_ifB hg hq wT.guard wF.guard, gskT_ifN hg hq wT.left wF.left,
    gskT_ifN hg hq wT.right wF.right,
    Examples.TT.ifTm g (gsa14NatIfM g pT pF aT aF bT bF) wT.term wF.term q,
    ginConv hg (ginT_if hg hM (ginConv hg wT.typed eT.symm) (ginConv hg wF.typed eF.symm) hq)
      (gsa14NatIfM_at hg wT.guard wF.guard wT.left wF.left wT.right wF.right hq)⟩

end
end Gat
end TreeCalculus
