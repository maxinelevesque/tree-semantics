/-
# Actual guarded multiplication rule from the universal internal IH

The truth lambda captures the actual induction hypothesis and reindexes it
along its context projection. The original numeric proof and syntax fuels
remain separate and unchanged through both recursive applications.

* **`gsa14FragMulImp`**: the actual multiplication-congruence proof function
  for arbitrary original numeric endpoints and certificate fields.

Not proved here. The completed numeric certificate induction or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragMul
import TreeCalculus.GatSelfAcceptFragRuleSub
import TreeCalculus.GatSelfAcceptWordProofSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m a b dp z h : Tm}

def gsa14FragMulImp (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14FragSoundAll g n)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b)) :
    gsa14NatImp g (gsa14FragMul (gskAlgT g) (gsa14FragValidI g n m) a b dp)
      (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hP := gsa14FragMul_typed hg hn hm ha hb hdp
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have hmW := gseT_wkN hg hA hm
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hdpW := gseT_wkN hg hA hdp
  have hzW := gseT_wkN hg hA hz
  have hIH := gseT_wkF gsa14FragSoundAll_fam hg hA hn hh
  have eV := gsa14FragMulSub hE hg hp hn hm ha hb hdp
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eV))
  let w := gsa14FragMulAction hE hnW hmW haW hbW hdpW hzW hIH
    (gsa14MonProofSub hE hg hp hm ha pA) (gsa14MonProofSub hE hg hp hm hb pB)
    ⟨gsa14FragMul_typed hE hnW hmW haW hbW hdpW, _, hInput⟩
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
