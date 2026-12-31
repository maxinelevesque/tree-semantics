/-
# One actual internal fixed-budget multiplication-action recursor

The universal motive ranges over original numeric term codes and suffixes.
Its premise is syntactic recognition and the original binary operation
view. The actual stability proof supplies the common child budget.

* **`gsa14WordBinaryInd_typed`**: one actual dependent natural recursor
  proves the same-budget multiplication-action law at every fuel.
* **`gsa14WordBinaryOriginal`**: apply the internal universal proof to
  arbitrary open code and suffix inputs.

Not proved here. Uniform numeric fragment certificate soundness or
arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptWordBinaryFam
import TreeCalculus.GatSelfAcceptWordProof

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n t z : Tm}

def gsa14WordBinaryZero (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14WordBinaryGuard g (giZero g) t)
      (gsa14WordDecI g (giZero g) t z) (gsa14WordBinAct g (giZero g) t z) := by
  have hT := gsa14MonTOK_typed hg (ginT_zero hg) ht
  have hV := gsa14FragBinary_typed hg ht
  have hD := gsa14WordDec_typed hg (ginT_zero hg) ht hz
  have hB := gsa14WordBinAct_typed hg (ginT_zero hg) ht hz
  let w := gsa14NatImpConvert hg (gsa14NatImpFalse hg hD hB) hT hD hB
    (gsa14MonTOKZero hg ht).symm (.refl hD) (.refl hB)
  let m : gsa14MonoWitness g (gsa14WordBinaryGuard g (giZero g) t) (gsa14MonTOKI g (giZero g) t) :=
    ⟨gsa14WordBinaryGuard_typed hg (ginT_zero hg) ht, hT,
      gsa14AndLeft g (gsa14MonTOKI g (giZero g) t) (gsa14FragBinary (gskAlgT g) t),
      gsa14AndLeft_typed hg hT hV⟩
  exact gsa14NatImpPre hg m w

def gsa14WordBinarySuccGuard (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14WordBinaryGuard g (giSucc g n) t)
      (gsa14WordDecI g (giSucc g n) t z) (gsa14WordBinAct g (giSucc g n) t z) := by
  have hP := gsa14WordBinaryGuard_typed hg (ginT_succ hg hn) ht
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have htW := gseT_wkN hg hA ht
  have hzW := gseT_wkN hg hA hz
  have eT := Derivable.refl htW
  have eZ := Derivable.refl hzW
  have eS := ginSuccSub hE hg hn hp
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans
      (gsa14Truth_cong hE (gsa14WordBinaryGuardSub hE hg hp (ginT_succ hg hn) ht eS eT)))
  have hTW := gsa14MonTOK_typed hE (ginT_succ hE hnW) htW
  have hVW := gsa14FragBinary_typed hE htW
  let A := gsa14Truth g (gsa14WordBinaryGuard g (giSucc g n) t)
  let E := ext g A
  let p : gsa14BoolProof E (gsa14WordBinaryGuard E (giSucc E (gseWkN g A n)) (gseWkN g A t)) :=
    ⟨gsa14WordBinaryGuard_typed hE (ginT_succ hE hnW) htW, _, hInput⟩
  let w := gsa14WordBinarySucc hE hnW htW hzW
    (gsa14FragAndProofL hE hTW hVW p) (gsa14FragAndProofR hE hTW hVW p)
  have hD := gsa14WordDec_typed hg (ginT_succ hg hn) ht hz
  have hB := gsa14WordBinAct_typed hg (ginT_succ hg hn) ht hz
  have eD := gsa14WordDecSub hE hg hp (ginT_succ hg hn) ht hz eS eT eZ
  have eB := gsa14WordBinActSub hE hg hp (ginT_succ hg hn) ht hz eS eT eZ
  exact gsa14NatImpIntro hg hP hD hB
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hD) (gslT_subN hE hg hp hB) eD.symm eB.symm)

/-- Two literal natural lambdas introduce the code and suffix quantifiers. -/
def gsa14WordBinaryIntro (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (body : {t : Tm // GinT t (TmS (giNE (giNE g))
      (gsa14WordBinaryF (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))))}) :
    {t : Tm // GinT t (TmS g (gsa14WordBinaryAll g n))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hN2 := gseT_WN h1 (gseT_WN hg hn)
  have hT2 := gseT_WN h1 (ginT_qN hg)
  have hZ2 := ginT_qN h1
  have hF := gsa14WordBinaryF_fam.ty h2 hN2 hT2 hZ2
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsiPi3 gsa14WordBinaryF (giNE g) (gseWN g n) (qS g (giNatTy g)))
    (Examples.TT.lamTm (giNE g) (giNatTy (giNE g))
      (gsa14WordBinaryF (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))) body.val), ?_⟩
  exact ginT_lam hg (ginT_nat hg) (ginT_pi h1 (ginT_nat h1) hF)
    (ginT_lam h1 (ginT_nat h1) hF body.property)

def gsa14WordBinaryBase (hg : GinT g Con) :
    {t : Tm // GinT t (TmS g (gsa14WordBinaryAll g (giZero g)))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hT := gseT_WN h1 (ginT_qN hg)
  have hZ := ginT_qN h1
  let w := gsa14WordBinaryZero h2 hT hZ
  have eN := (gseWkZero h1 (ginT_nat h1) (gseWkZero hg (ginT_nat hg) (.refl (ginT_zero hg)))).symm
  have eF := gsa14WordBinaryF_fam.cong h2 (ginT_zero h2) hT hZ eN (.refl hT) (.refl hZ)
  exact gsa14WordBinaryIntro hg (ginT_zero hg) ⟨w.term, ginConv h2 w.typed eF⟩

def gsa14WordBinaryStep (hg : GinT g Con) :
    {t : Tm // GinT t (TmS (gseE gsa14WordBinaryAll g)
      (gsa14WordBinaryAll (gseE gsa14WordBinaryAll g)
        (giSucc (gseE gsa14WordBinaryAll g) (gsePV gsa14WordBinaryAll g))))} := by
  have hE := gseT_E gsa14WordBinaryAll_fam hg
  have hN := gseT_PV gsa14WordBinaryAll_fam hg
  have h1 := ginT_NE hE
  have h2 := ginT_NE h1
  have hN1 := gseT_WN hE hN
  have hN2 := gseT_WN h1 hN1
  have hT := gseT_WN h1 (ginT_qN hE)
  have hZ := ginT_qN h1
  let w := gsa14WordBinarySuccGuard h2 hN2 hT hZ
  have eN := (gseWkSucc h1 (ginT_nat h1) hN1
    (gseWkSucc hE (ginT_nat hE) hN (.refl (ginT_succ hE hN)))).symm
  have eF := gsa14WordBinaryF_fam.cong h2 (ginT_succ h2 hN2) hT hZ eN (.refl hT) (.refl hZ)
  exact gsa14WordBinaryIntro hE (ginT_succ hE hN) ⟨w.term, ginConv h2 w.typed eF⟩

def gsa14WordBinaryInd (hg : GinT g Con) (n : Tm) : Tm :=
  giRec g (gseM gsa14WordBinaryAll g) (gsa14WordBinaryBase hg).val (gsa14WordBinaryStep hg).val n

theorem gsa14WordBinaryInd_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14WordBinaryInd hg n) (TmS g (gsa14WordBinaryAll g n)) :=
  gseInd gsa14WordBinaryAll_fam hg (gsa14WordBinaryBase hg).property (gsa14WordBinaryStep hg).property hn

def gsa14WordBinaryOriginal (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14WordBinaryGuard g n t) (gsa14WordDecI g n t z) (gsa14WordBinAct g n t z) :=
  let h1 := gseApPi (gsiPi3_fam gsa14WordBinaryF_fam) hg hn (gsa14WordBinaryInd_typed hg hn) ht
  ⟨gsa14WordBinaryGuard_typed hg hn ht, gsa14WordDec_typed hg hn ht hz, gsa14WordBinAct_typed hg hn ht hz,
    gsiApl3 gsa14WordBinaryF g n t (gseApl (gsiPi3 gsa14WordBinaryF) g n (gsa14WordBinaryInd hg n) t) z,
    gsiApPi3 gsa14WordBinaryF_fam hg hn ht h1 hz⟩

end
end Gat
end TreeCalculus
