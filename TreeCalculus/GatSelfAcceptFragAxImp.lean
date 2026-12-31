/-
# Actual guarded proof functions for the original monoid axioms

The local fixed-budget action identities are assembled under explicit
truth lambdas. Every captured syntactic proof is reindexed by actual source
substitution, and each endpoint is converted back by decoder naturality.

* **`gsa14FragUnitLImp`**, **`gsa14FragUnitRImp`**,
  **`gsa14FragAssocImp`**: actual proof functions for the three original
  monoid axiom views at an arbitrary fixed global syntax budget.

Not proved here. The completed numeric certificate induction or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragAssoc
import TreeCalculus.GatSelfAcceptFragRuleSub
import TreeCalculus.GatSelfAcceptWordProofSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g m a b σ z : Tm}

def gsa14FragUnitLImp (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) :
    gsa14NatImp g (gsa14FragUnitL (gskAlgT g) a b σ) (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hP := gsa14FragUnitL_typed hg ha hb hσ
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hmW := gseT_wkN hg hA hm
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hσW := gseT_wkN hg hA hσ
  have hzW := gseT_wkN hg hA hz
  have eV := gsa14FragUnitLSub hE hg hp ha hb hσ
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eV))
  let w := gsa14FragUnitLAction hE hmW haW hbW hσW hzW
    (gsa14MonProofSub hE hg hp hm ha pA)
    ⟨gsa14FragUnitL_typed hE haW hbW hσW, _, hInput⟩
  have hL := gsa14WordDec_typed hg hm ha hz
  have hR := gsa14WordDec_typed hg hm hb hz
  have eM := Derivable.refl hmW
  have eZ := Derivable.refl hzW
  have eL := gsa14WordDecSub hE hg hp hm ha hz eM (.refl haW) eZ
  have eR := gsa14WordDecSub hE hg hp hm hb hz eM (.refl hbW) eZ
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

def gsa14FragUnitRImp (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) :
    gsa14NatImp g (gsa14FragUnitR (gskAlgT g) a b σ) (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hP := gsa14FragUnitR_typed hg ha hb hσ
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hmW := gseT_wkN hg hA hm
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hσW := gseT_wkN hg hA hσ
  have hzW := gseT_wkN hg hA hz
  have eV := gsa14FragUnitRSub hE hg hp ha hb hσ
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eV))
  let w := gsa14FragUnitRAction hE hmW haW hbW hσW hzW
    (gsa14MonProofSub hE hg hp hm ha pA)
    ⟨gsa14FragUnitR_typed hE haW hbW hσW, _, hInput⟩
  have hL := gsa14WordDec_typed hg hm ha hz
  have hR := gsa14WordDec_typed hg hm hb hz
  have eM := Derivable.refl hmW
  have eZ := Derivable.refl hzW
  have eL := gsa14WordDecSub hE hg hp hm ha hz eM (.refl haW) eZ
  have eR := gsa14WordDecSub hE hg hp hm hb hz eM (.refl hbW) eZ
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

def gsa14FragAssocImp (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b)) :
    gsa14NatImp g (gsa14FragAssoc (gskAlgT g) (gsa14MonTOKI g m) a b σ) (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hP := gsa14FragAssoc_typed hg hm ha hb hσ
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hmW := gseT_wkN hg hA hm
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hσW := gseT_wkN hg hA hσ
  have hzW := gseT_wkN hg hA hz
  have eV := gsa14FragAssocSub hE hg hp hm ha hb hσ
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eV))
  let w := gsa14FragAssocAction hE hmW haW hbW hσW hzW
    (gsa14MonProofSub hE hg hp hm ha pA) (gsa14MonProofSub hE hg hp hm hb pB)
    ⟨gsa14FragAssoc_typed hE hmW haW hbW hσW, _, hInput⟩
  have hL := gsa14WordDec_typed hg hm ha hz
  have hR := gsa14WordDec_typed hg hm hb hz
  have eM := Derivable.refl hmW
  have eZ := Derivable.refl hzW
  have eL := gsa14WordDecSub hE hg hp hm ha hz eM (.refl haW) eZ
  have eR := gsa14WordDecSub hE hg hp hm hb hz eM (.refl hbW) eZ
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

end
end Gat
end TreeCalculus
