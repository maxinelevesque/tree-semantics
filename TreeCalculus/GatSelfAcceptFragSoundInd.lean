/-
# One actual internal soundness term for original numeric monoid certificates

The dependent natural-number recursor has an internal universal induction
hypothesis over global syntax budget, original coded problem and suffix.
Every recursive premise is applied inside the object theory. The grammar
checks only original tags, contexts, operation indices and syntax fuels.

* **`gsa14FragSoundInd_typed`**: the actual dependent recursor proves
  restricted original-code soundness at arbitrary open proof fuel.
* **`gsa14FragSoundPf_typed`**: one closed term proves, for all numeric
  proof fuel, syntax budget, original problem and suffix, that restricted
  syntactic recognition implies equality of the two decoded word actions.

Not proved here. Inversion of arbitrary recognized term codes to the
external ordered-word grammar, or the explicit whole-checker-premise
corollary. No model truth is substituted for an internal derivation.
-/
import TreeCalculus.GatSelfAcceptFragStepSound

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n : Tm}

/-- Three literal natural binders close global budget, problem and suffix. -/
def gsa14FragSoundIntro (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (body : {t : Tm // GinT t (TmS (gseG3 g)
      (gsa14FragLeafF (gseG3 g) (gseWN (giNE (giNE g)) (gseWN (giNE g) (gseWN g n)))
        (gseV3a g) (gseV3b g) (gseV3c g)))}) :
    {t : Tm // GinT t (TmS g (gsa14FragSoundAll g n))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have hn3 := gseT_WN h2 (gseT_WN h1 (gseT_WN hg hn))
  have hm3 := gseT_WN h2 (gseT_WN h1 (ginT_qN hg))
  have hx3 := gseT_WN h2 (ginT_qN h1)
  have hz3 := ginT_qN h2
  have hF := gsa14FragLeafF_fam.ty h3 hn3 hm3 hx3 hz3
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsiPi3 gsa14FragSoundF (giNE g) (gseWN g n) (qS g (giNatTy g)))
    (Examples.TT.lamTm (giNE g) (giNatTy (giNE g))
      (gsa14FragSoundF (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g))))
      (Examples.TT.lamTm (giNE (giNE g)) (giNatTy (giNE (giNE g)))
        (gsa14FragLeafF (gseG3 g) (gseWN (giNE (giNE g)) (gseWN (giNE g) (gseWN g n)))
          (gseV3a g) (gseV3b g) (gseV3c g)) body.val)), ?_⟩
  exact ginT_lam hg (ginT_nat hg) (ginT_pi h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF))
    (ginT_lam h1 (ginT_nat h1) (ginT_pi h2 (ginT_nat h2) hF)
      (ginT_lam h2 (ginT_nat h2) hF body.property))

def gsa14FragSoundBase (hg : GinT g Con) :
    {t : Tm // GinT t (TmS g (gsa14FragSoundAll g (giZero g)))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have hm := gseT_WN h2 (gseT_WN h1 (ginT_qN hg))
  have hx := gseT_WN h2 (ginT_qN h1)
  have hz := ginT_qN h2
  have hL := gsa14WordDec_typed h3 hm (gsa14FragEqLeft_typed h3 hx) hz
  have hR := gsa14WordDec_typed h3 hm (gsa14FragEqRight_typed h3 hx) hz
  let w := gsa14NatImpConvert h3 (gsa14NatImpFalse h3 hL hR)
    (gsa14FragValid_typed h3 (ginT_zero h3) hm hx) hL hR
    (gsa14FragValidZero h3 hm hx).symm (.refl hL) (.refl hR)
  have eN := (gseWkZero h2 (ginT_nat h2)
    (gseWkZero h1 (ginT_nat h1) (gseWkZero hg (ginT_nat hg) (.refl (ginT_zero hg))))).symm
  have ec := gsa14FragLeafF_fam.cong h3 (ginT_zero h3) hm hx hz eN (.refl hm) (.refl hx) (.refl hz)
  exact gsa14FragSoundIntro hg (ginT_zero hg) ⟨w.term, ginConv h3 w.typed ec⟩

def gsa14FragSoundStep (hg : GinT g Con) :
    {t : Tm // GinT t (TmS (gseE gsa14FragSoundAll g)
      (gsa14FragSoundAll (gseE gsa14FragSoundAll g)
        (giSucc (gseE gsa14FragSoundAll g) (gsePV gsa14FragSoundAll g))))} := by
  have hE := gseT_E gsa14FragSoundAll_fam hg
  have hn := gseT_PV gsa14FragSoundAll_fam hg
  have hIH := gseInd_hyp gsa14FragSoundAll_fam hg
  have h1 := ginT_NE hE
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have hn1 := gseT_WN hE hn
  have hn2 := gseT_WN h1 hn1
  have hn3 := gseT_WN h2 hn2
  have hm := gseT_WN h2 (gseT_WN h1 (ginT_qN hE))
  have hx := gseT_WN h2 (ginT_qN h1)
  have hz := ginT_qN h2
  have hIH1 := gseT_wkF gsa14FragSoundAll_fam hE (ginT_nat hE) hn hIH
  have hIH2 := gseT_wkF gsa14FragSoundAll_fam h1 (ginT_nat h1) hn1 hIH1
  have hIH3 := gseT_wkF gsa14FragSoundAll_fam h2 (ginT_nat h2) hn2 hIH2
  let w := gsa14FragStepSound h3 hn3 hm hx hz hIH3
  have eN := (gseWkSucc h2 (ginT_nat h2) hn2
    (gseWkSucc h1 (ginT_nat h1) hn1
      (gseWkSucc hE (ginT_nat hE) hn (.refl (ginT_succ hE hn))))).symm
  have ec := gsa14FragLeafF_fam.cong h3 (ginT_succ h3 hn3) hm hx hz eN (.refl hm) (.refl hx) (.refl hz)
  exact gsa14FragSoundIntro hE (ginT_succ hE hn) ⟨w.term, ginConv h3 w.typed ec⟩

def gsa14FragSoundInd (hg : GinT g Con) (n : Tm) : Tm :=
  giRec g (gseM gsa14FragSoundAll g) (gsa14FragSoundBase hg).val (gsa14FragSoundStep hg).val n

theorem gsa14FragSoundInd_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14FragSoundInd hg n) (TmS g (gsa14FragSoundAll g n)) :=
  gseInd gsa14FragSoundAll_fam hg (gsa14FragSoundBase hg).property (gsa14FragSoundStep hg).property hn

end

def gsa14FragSoundPf : Tm :=
  Examples.TT.lamTm Examples.TT.emp (giNatTy Examples.TT.emp)
    (gsa14FragSoundAll (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (gsa14FragSoundInd (ginT_NE ginT_emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))

def gsa14FragSoundTy : Tm :=
  Examples.TT.piTy Examples.TT.emp (giNatTy Examples.TT.emp)
    (gsa14FragSoundAll (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))

theorem gsa14FragSoundPf_typed : GinT gsa14FragSoundPf (TmS Examples.TT.emp gsa14FragSoundTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp)
    (gsa14FragSoundAll_fam.ty (ginT_NE ginT_emp) (ginT_qN ginT_emp))
    (gsa14FragSoundInd_typed (ginT_NE ginT_emp) (ginT_qN ginT_emp))

end Gat
end TreeCalculus
