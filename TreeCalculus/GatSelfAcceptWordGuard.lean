/-
# Syntax-only Boolean guards for actual numeric identity proofs

The guard changes only the premise. Both branches prove the same numeric
identity, so discarded malformed-code branches can use false elimination
without changing the decoder endpoints.

* **`gsa14NatImpGuardIf`**: an actual dependent Boolean case function joins
  two syntax premises with common numeric endpoints.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordIf

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14NatGuardM (g pT pF a b : Tm) : Tm :=
  let E := Examples.TT.boolE g
  let A := ginBo g
  gsa14NatImpF E (gskIfB E (qS g A) (gseWkB g A pT) (gseWkB g A pF))
    (gseWkN g A a) (gseWkN g A b)

section
variable {g pT pF a b q : Tm}

theorem gsa14NatGuardM_typed (hg : GinT g Con) (hpT : GinT pT (TmS g (ginBo g)))
    (hpF : GinT pF (TmS g (ginBo g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) :
    GinT (gsa14NatGuardM g pT pF a b) (Ty (Examples.TT.boolE g)) :=
  gsa14NatImpF_typed (ginT_ext hg (ginT_bool hg))
    (gskT_ifB (ginT_ext hg (ginT_bool hg)) (ginT_qB hg)
      (gseT_wkB hg (ginT_bool hg) hpT) (gseT_wkB hg (ginT_bool hg) hpF))
    (gseT_wkN hg (ginT_bool hg) ha) (gseT_wkN hg (ginT_bool hg) hb)

theorem gsa14NatGuardM_at (hg : GinT g Con) (hpT : GinT pT (TmS g (ginBo g)))
    (hpF : GinT pF (TmS g (ginBo g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hq : GinT q (TmS g (ginBo g))) :
    GinE (tySub g (Examples.TT.boolE g) (gsa14NatGuardM g pT pF a b) (Examples.TT.sgB g q))
      (gsa14NatImpF g (gskIfB g q pT pF) a b) (Ty g) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hq
  have hQ := ginT_qB hg
  have eP := (gslS_ifSub hg hE hs (gseT_wkB hg hB hpT) (gseT_wkB hg hB hpF) hQ).trans
    (gslCongIf hg (gseS_wkSgB hg hB hpT hq) (gseS_wkSgB hg hB hpF hq)
      (gseS_qB hg hq) (gslT_subB hg hE hs hQ))
  exact (gsa14NatImpF_sub hg hE hs
    (gskT_ifB hE hQ (gseT_wkB hg hB hpT) (gseT_wkB hg hB hpF))
    (gseT_wkN hg hB ha) (gseT_wkN hg hB hb)).trans
      (gsa14NatImpF_cong hg eP (gseS_wkSgN hg hB ha hq) (gseS_wkSgN hg hB hb hq))

/-- Actual Boolean case analysis when only the syntactic premise varies. -/
def gsa14NatImpGuardIf (hg : GinT g Con) (hq : GinT q (TmS g (ginBo g)))
    (wT : gsa14NatImp g pT a b) (wF : gsa14NatImp g pF a b) :
    gsa14NatImp g (gskIfB g q pT pF) a b := by
  have hM := gsa14NatGuardM_typed hg wT.guard wF.guard wT.left wT.right
  have eT := (gsa14NatGuardM_at hg wT.guard wF.guard wT.left wT.right (ginT_true hg)).trans
    (gsa14NatImpF_cong hg (gseS_ifTrueB hg wT.guard wF.guard) (.refl wT.left) (.refl wT.right))
  have eF := (gsa14NatGuardM_at hg wT.guard wF.guard wT.left wT.right (ginT_false hg)).trans
    (gsa14NatImpF_cong hg (gslS_ifFalse hg wT.guard wF.guard) (.refl wT.left) (.refl wT.right))
  exact ⟨gskT_ifB hg hq wT.guard wF.guard, wT.left, wT.right,
    Examples.TT.ifTm g (gsa14NatGuardM g pT pF a b) wT.term wF.term q,
    ginConv hg (ginT_if hg hM (ginConv hg wT.typed eT.symm) (ginConv hg wF.typed eF.symm) hq)
      (gsa14NatGuardM_at hg wT.guard wF.guard wT.left wT.right hq)⟩

end
end Gat
end TreeCalculus
