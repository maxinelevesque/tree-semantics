/-
# One actual internal word-decoder stability proof term

The dependent natural-number recursor uses the internal universal IH, the
syntax-only recognizer, and actual identity transport for Cantor projections.
The final term quantifies over arbitrary numeric fuel, original term code,
and suffix. Its premise is syntactic recognition, not word equality.

* **`gsa14WordStablePf_typed`**: one closed term proves that recognition at
  fuel `n` implies equality of the actual decoder values at `succ n` and
  `n`, for every original code and every suffix.

Not proved here. Internal soundness for accepted numeric fragment proof
codes; this is the required stable-action invariant for that induction.
-/
import TreeCalculus.GatSelfAcceptWordStableStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The actual successor proof in the literal natural eliminator's context. -/
def gsa14WordStableStep {g : Tm} (hg : GinT g Con) :
    { t : Tm // GinT t (TmS (gseE gsa14WordStableAll g)
      (gsa14WordStableAll (gseE gsa14WordStableAll g)
        (giSucc (gseE gsa14WordStableAll g) (gsePV gsa14WordStableAll g)))) } :=
  gsa14WordStableStepAll (gseT_E gsa14WordStableAll_fam hg) (gseT_PV gsa14WordStableAll_fam hg)
    (gseInd_hyp gsa14WordStableAll_fam hg)

def gsa14WordStableInd {g : Tm} (hg : GinT g Con) (n : Tm) : Tm :=
  giRec g (gseM gsa14WordStableAll g) (gsa14WordStableBase hg).val (gsa14WordStableStep hg).val n

theorem gsa14WordStableInd_typed {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14WordStableInd hg n) (TmS g (gsa14WordStableAll g n)) :=
  gseInd gsa14WordStableAll_fam hg (gsa14WordStableBase hg).property (gsa14WordStableStep hg).property hn

def gsa14WordStableF (g n t z : Tm) : Tm :=
  gsa14NatImpF g (gsa14MonTOKI g n t) (gsa14WordDecI g (giSucc g n) t z) (gsa14WordDecI g n t z)

theorem gsa14WordStableF_typed {g n t z : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordStableF g n t z) (Ty g) :=
  gsa14NatImpF_typed hg (gsa14MonTOK_typed hg hn ht)
    (gsa14WordDec_typed hg (ginT_succ hg hn) ht hz) (gsa14WordDec_typed hg hn ht hz)

/-- Original-code and suffix interface to the actual internal recursor proof. -/
def gsa14WordStableOriginal {g n t z : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14MonTOKI g n t) (gsa14WordDecI g (giSucc g n) t z) (gsa14WordDecI g n t z) := by
  let A := gsa14Truth g (gsa14MonTOKI g n t)
  have hP := gsa14MonTOK_typed hg hn ht
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have htW := gseT_wkN hg hA ht
  have hzW := gseT_wkN hg hA hz
  have eN := Derivable.refl hnW
  have eT := Derivable.refl htW
  have eZ := Derivable.refl hzW
  have hH := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE (gsa14MonTOKSub hE hg hp hn ht eN eT)))
  have hPair := gskT_pair hE htW hzW
  have pPair := gsa14MonPairTruth hE hnW htW hzW ⟨gsa14MonTOK_typed hE hnW htW, qS g A, hH⟩
  have w := gsa14NatImpApply hE
    (gsa14WordStableIH hE hnW (gsa14WordStableInd_typed hE hnW) hPair) pPair.typed
  have hL := gsa14WordDec_typed hg (ginT_succ hg hn) ht hz
  have hR := gsa14WordDec_typed hg hn ht hz
  have eL := gsa14WordDecSub hE hg hp (ginT_succ hg hn) ht hz (ginSuccSub hE hg hn hp) eT eZ
  have eR := gsa14WordDecSub hE hg hp hn ht hz eN eT eZ
  exact gsa14NatImpIntro hg hP hL hR (gsa14NatEqConvert hE w
    (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

def gsa14WordStableClosedBody :
    gsa14NatImp (gseG3 Examples.TT.emp)
      (gsa14MonTOKI (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp) (gseV3b Examples.TT.emp))
      (gsa14WordDecI (gseG3 Examples.TT.emp) (giSucc (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp))
        (gseV3b Examples.TT.emp) (gseV3c Examples.TT.emp))
      (gsa14WordDecI (gseG3 Examples.TT.emp) (gseV3a Examples.TT.emp)
        (gseV3b Examples.TT.emp) (gseV3c Examples.TT.emp)) :=
  let h0 := ginT_emp
  let h1 := ginT_NE h0
  let h2 := ginT_NE h1
  let h3 := ginT_NE h2
  let hn := gseT_WN h2 (gseT_WN h1 (ginT_qN h0))
  let ht := gseT_WN h2 (ginT_qN h1)
  let hz := ginT_qN h2
  gsa14WordStableOriginal (g := gseG3 Examples.TT.emp) (n := gseV3a Examples.TT.emp)
    (t := gseV3b Examples.TT.emp) (z := gseV3c Examples.TT.emp) h3 hn ht hz

def gsa14WordStablePf : Tm :=
  gseLam3 gsa14WordStableF (fun _ _ _ _ => gsa14WordStableClosedBody.term) Examples.TT.emp

def gsa14WordStableTy : Tm := gseAll3 gsa14WordStableF Examples.TT.emp

/-- One closed internal proof term, universally quantified over numeric fuel, code and suffix. -/
theorem gsa14WordStablePf_typed : GinT gsa14WordStablePf (TmS Examples.TT.emp gsa14WordStableTy) := by
  have h0 := ginT_emp
  have h1 := ginT_NE h0
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have hn := gseT_WN h2 (gseT_WN h1 (ginT_qN h0))
  have ht := gseT_WN h2 (ginT_qN h1)
  have hz := ginT_qN h2
  have hF := gsa14WordStableF_typed (g := gseG3 Examples.TT.emp) (n := gseV3a Examples.TT.emp)
    (t := gseV3b Examples.TT.emp) (z := gseV3c Examples.TT.emp) h3 hn ht hz
  exact ginT_lam h0 (ginT_nat h0) (ginT_pi h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF))
    (ginT_lam h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF)
      (ginT_lam h2 (ginT_nat h2) hF gsa14WordStableClosedBody.typed))

end Gat
end TreeCalculus
