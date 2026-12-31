/-
# Actual guarded reflexivity and transitivity action functions

Numeric equality tests are reflected by the internal equality bridge.
Transitivity extracts both actual truth proofs from the finite original
rule conjunction and composes their actual numeric identity proofs.

* **`gsa14WordEqGuard`**: original code equality gives a guarded actual
  equality of decoded actions at every open budget and suffix.
* **`gsa14NatImpSeq`**: actual transitivity under the original two-entry
  finite conjunction of recursive certificate guards.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordAllLogic
import TreeCalculus.GatSelfAcceptFragBool

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g m a b c p q z : Tm}

def gsa14WordEqGuard (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (ginEqI g a b) (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hP := ginT_eq hg ha hb
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hmW := gseT_wkN hg hA hm
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hzW := gseT_wkN hg hA hz
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE (gslEqSub hE hg hp ha hb)))
  let eCode := gsa14NatEqReflect hE haW hbW hInput
  let w := gsa14WordDecFirst hE hmW hzW eCode
  have hL := gsa14WordDec_typed hg hm ha hz
  have hR := gsa14WordDec_typed hg hm hb hz
  have eM := Derivable.refl hmW
  have eZ := Derivable.refl hzW
  have eL := gsa14WordDecSub hE hg hp hm ha hz eM (.refl haW) eZ
  have eR := gsa14WordDecSub hE hg hp hm hb hz eM (.refl hbW) eZ
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

def gsa14NatImpAndTrans (hg : GinT g Con) (w1 : gsa14NatImp g p a b) (w2 : gsa14NatImp g q b c) :
    gsa14NatImp g (gskAnd (gskAlgT g) p q) a c := by
  have hP := gskT_ifB hg w1.guard w2.guard (ginT_false hg)
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hPW := gslT_subB hE hg hp w1.guard
  have hQW := gslT_subB hE hg hp w2.guard
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE (gsa14And_sub hE hg hp w1.guard w2.guard)))
  let A := gsa14Truth g (gskAnd (gskAlgT g) p q)
  let E := ext g A
  let pW : gsa14BoolProof E (gskAnd (gskAlgT E) (gsa14SB E g (pS g A) p) (gsa14SB E g (pS g A) q)) :=
    ⟨gskT_ifB hE hPW hQW (ginT_false hE), _, hInput⟩
  let e1 := gsa14NatImpApply hE (gsa14NatImpSub hE hg hp w1) (gsa14FragAndProofL hE hPW hQW pW).typed
  let e2 := gsa14NatImpApply hE (gsa14NatImpSub hE hg hp w2) (gsa14FragAndProofR hE hPW hQW pW).typed
  exact gsa14NatImpIntro hg hP w1.left w2.right (gsa14NatEqTrans hE e1 e2)

def gsa14NatImpSeq (hg : GinT g Con) (w1 : gsa14NatImp g p a b) (w2 : gsa14NatImp g q b c) :
    gsa14NatImp g (gsa14FragAnds (gskAlgT g) [p, q]) a c := by
  have hTrue := ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  let m2 : gsa14MonoWitness g (gskAnd (gskAlgT g) q (ginEqI g (giNum g 0) (giNum g 0))) q :=
    ⟨gskT_ifB hg w2.guard hTrue (ginT_false hg), w2.guard,
      gsa14AndLeft g q (ginEqI g (giNum g 0) (giNum g 0)), gsa14AndLeft_typed hg w2.guard hTrue⟩
  exact gsa14NatImpPre hg (gsa14MonoAndW hg (gsa14MonoSame hg w1.guard) m2)
    (gsa14NatImpAndTrans hg w1 w2)

end
end Gat
end TreeCalculus
