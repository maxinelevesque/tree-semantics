/-
# Actual internal unit action at every decoder fuel

The natural-number eliminator quantifies over every original numeric code
and every suffix. Its only guard is the literal nullary-unit syntax view.
The successor proof selects the actual decoder branch; its IH is unused.

* **`gsa14WordUnitInd_typed`**: one actual dependent recursor proves the
  unit-action implication at arbitrary open fuel.
* **`gsa14WordUnitOriginal`**: apply that actual universal proof to an
  arbitrary open original code and suffix.

Not proved here. Uniform numeric fragment certificate soundness or
arbitrary recognized-code inversion.
-/
import TreeCalculus.GatSelfAcceptWordUnitFam
import TreeCalculus.GatSelfAcceptWordZero

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n t z : Tm}

def gsa14WordUnitZero (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14FragUnit (gskAlgT g) t) (gsa14WordDecI g (giZero g) t z) z :=
  gsa14NatImpConst hg (gsa14FragUnit_typed hg ht)
    ⟨gsa14WordDec_typed hg (ginT_zero hg) ht hz, hz, gsa14WordDecZeroPf g t z,
      gsa14WordDecZeroPf_typed hg ht hz⟩

def gsa14WordUnitSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14FragUnit (gskAlgT g) t) (gsa14WordDecI g (giSucc g n) t z) z := by
  have hP := gsa14FragUnit_typed hg ht
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have htW := gseT_wkN hg hA ht
  have hzW := gseT_wkN hg hA hz
  have eN := Derivable.refl hnW
  have eT := Derivable.refl htW
  have eZ := Derivable.refl hzW
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE (gsa14FragUnitSub hE hg hp ht eT)))
  let w := gsa14NatEqTrans hE (gsa14WordDecSuccId hE hnW htW hzW)
    (gsa14WordTZUnit hE (gsa14WordFun_typed hE hnW) htW hzW
      ⟨gsa14FragUnit_typed hE htW, _, hInput⟩)
  have hD := gsa14WordDec_typed hg (ginT_succ hg hn) ht hz
  have eD := gsa14WordDecSub hE hg hp (ginT_succ hg hn) ht hz (ginSuccSub hE hg hn hp) eT eZ
  exact gsa14NatImpIntro hg hP hD hz
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hD) hzW eD.symm (.refl hzW))

/-- Two literal natural lambdas introduce the code and suffix quantifiers. -/
def gsa14WordUnitIntro (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (body : {t : Tm // GinT t (TmS (giNE (giNE g))
      (gsa14WordUnitF (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))))}) :
    {t : Tm // GinT t (TmS g (gsa14WordUnitAll g n))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hN2 := gseT_WN h1 (gseT_WN hg hn)
  have hT2 := gseT_WN h1 (ginT_qN hg)
  have hZ2 := ginT_qN h1
  have hF := gsa14WordUnitF_fam.ty h2 hN2 hT2 hZ2
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsiPi3 gsa14WordUnitF (giNE g) (gseWN g n) (qS g (giNatTy g)))
    (Examples.TT.lamTm (giNE g) (giNatTy (giNE g))
      (gsa14WordUnitF (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))) body.val), ?_⟩
  exact ginT_lam hg (ginT_nat hg) (ginT_pi h1 (ginT_nat h1) hF)
    (ginT_lam h1 (ginT_nat h1) hF body.property)

def gsa14WordUnitBase (hg : GinT g Con) :
    {t : Tm // GinT t (TmS g (gsa14WordUnitAll g (giZero g)))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hT := gseT_WN h1 (ginT_qN hg)
  have hZ := ginT_qN h1
  let w := gsa14WordUnitZero h2 hT hZ
  have eN := (gseWkZero h1 (ginT_nat h1) (gseWkZero hg (ginT_nat hg) (.refl (ginT_zero hg)))).symm
  have eF := gsa14WordUnitF_fam.cong h2 (ginT_zero h2) hT hZ eN (.refl hT) (.refl hZ)
  exact gsa14WordUnitIntro hg (ginT_zero hg) ⟨w.term, ginConv h2 w.typed eF⟩

def gsa14WordUnitStep (hg : GinT g Con) :
    {t : Tm // GinT t (TmS (gseE gsa14WordUnitAll g)
      (gsa14WordUnitAll (gseE gsa14WordUnitAll g)
        (giSucc (gseE gsa14WordUnitAll g) (gsePV gsa14WordUnitAll g))))} := by
  have hE := gseT_E gsa14WordUnitAll_fam hg
  have hN := gseT_PV gsa14WordUnitAll_fam hg
  have h1 := ginT_NE hE
  have h2 := ginT_NE h1
  have hN1 := gseT_WN hE hN
  have hN2 := gseT_WN h1 hN1
  have hT := gseT_WN h1 (ginT_qN hE)
  have hZ := ginT_qN h1
  let w := gsa14WordUnitSucc h2 hN2 hT hZ
  have eN := (gseWkSucc h1 (ginT_nat h1) hN1
    (gseWkSucc hE (ginT_nat hE) hN (.refl (ginT_succ hE hN)))).symm
  have eF := gsa14WordUnitF_fam.cong h2 (ginT_succ h2 hN2) hT hZ eN (.refl hT) (.refl hZ)
  exact gsa14WordUnitIntro hE (ginT_succ hE hN) ⟨w.term, ginConv h2 w.typed eF⟩

def gsa14WordUnitInd (hg : GinT g Con) (n : Tm) : Tm :=
  giRec g (gseM gsa14WordUnitAll g) (gsa14WordUnitBase hg).val (gsa14WordUnitStep hg).val n

theorem gsa14WordUnitInd_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14WordUnitInd hg n) (TmS g (gsa14WordUnitAll g n)) :=
  gseInd gsa14WordUnitAll_fam hg (gsa14WordUnitBase hg).property (gsa14WordUnitStep hg).property hn

def gsa14WordUnitOriginal (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g (gsa14FragUnit (gskAlgT g) t) (gsa14WordDecI g n t z) z :=
  let h1 := gseApPi (gsiPi3_fam gsa14WordUnitF_fam) hg hn (gsa14WordUnitInd_typed hg hn) ht
  ⟨gsa14FragUnit_typed hg ht, gsa14WordDec_typed hg hn ht hz, hz,
    gsiApl3 gsa14WordUnitF g n t (gseApl (gsiPi3 gsa14WordUnitF) g n (gsa14WordUnitInd hg n) t) z,
    gsiApPi3 gsa14WordUnitF_fam hg hn ht h1 hz⟩

end
end Gat
end TreeCalculus
