/-
# A single internal fuel-induction proof of checker acceptance implication

The proof uses the actual dependent natural-number eliminator with an
internal `Π p x` hypothesis. Recursive branch witnesses are obtained by
applying that object hypothesis to the requested problem code.

* **`gsa14MonoInd_typed`** types the actual `natrec` proof at arbitrary open fuel.
* **`gsa14MonoImpPf_typed`** types one closed proof term of
  `Π n p x. Id Bool (chk n p x) true → Id Bool (chk (succ n) p x) true`.

Not proved here. Conversion to the requested Boolean-absorption identity,
or internal monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptMonoBase
import TreeCalculus.GatSelfAcceptStepMono

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Applying the actual two natural quantifiers of the induction hypothesis. -/
def gsa14MonoAllAp (g n p x f : Tm) : Tm :=
  gsiApl3 gsa14MonoChk g n p (gseApl (gsiPi3 gsa14MonoChk) g n f p) x

theorem gsa14MonoAllAp_typed {g n p x f : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hp : GinT p (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) (hf : GinT f (TmS g (gsa14MonoAll g n))) :
    GinT (gsa14MonoAllAp g n p x f) (TmS g (gsa14MonoChk g n p x)) :=
  gsiApPi3 gsa14MonoChk_fam hg hn hp (gseApPi (gsiPi3_fam gsa14MonoChk_fam) hg hn hf hp) hx

/-- Actual successor proof data; the variable hypothesis is applied internally. -/
def gsa14MonoStep {G : Tm} (hG : GinT G Con) :
    {t : Tm // GinT t (TmS (gseE gsa14MonoAll G)
      (gsa14MonoAll (gseE gsa14MonoAll G) (giSucc (gseE gsa14MonoAll G) (gsePV gsa14MonoAll G))))} := by
  let E := gseE gsa14MonoAll G
  let m := gsePV gsa14MonoAll G
  have hE := gseT_E gsa14MonoAll_fam hG
  have hm := gseT_PV gsa14MonoAll_fam hG
  have hIH := gseInd_hyp gsa14MonoAll_fam hG
  have h1 := ginT_NE hE
  have h2 := ginT_NE h1
  have hm1 := gseT_WN hE hm
  have hm2 := gseT_WN h1 hm1
  have hn1 := gseT_WN hE (ginT_succ hE hm)
  have hn2 := gseT_WN h1 hn1
  have hp1 := ginT_qN hE
  have hp2 := gseT_WN h1 hp1
  have hx2 := ginT_qN h1
  have hIH1 := gseT_wkF gsa14MonoAll_fam hE (ginT_nat hE) hm hIH
  have hIH2 := gseT_wkF gsa14MonoAll_fam h1 (ginT_nat h1) hm1 hIH1
  let m2 := gseWN (giNE E) (gseWN E m)
  let p2 := gseWN (giNE E) (qS E (giNatTy E))
  let x2 := qS (giNE E) (giNatTy (giNE E))
  let I2 := gseWk (giNE E) (giNatTy (giNE E))
    (gsa14MonoAll (giNE E) (gseWN E m))
    (gseWk E (giNatTy E) (gsa14MonoAll E m) (qS (giNE G) (gseM gsa14MonoAll G)))
  have hR : ∀ a : Tm, GinT a (TmS (giNE (giNE E)) (giNatTy (giNE (giNE E)))) →
      gsa14MonoWitness (giNE (giNE E))
        (gskApB (giNE (giNE E)) (gskChkI (giNE (giNE E)) m2 p2) a)
        (gskApB (giNE (giNE E)) (gskChkI (giNE (giNE E)) (giSucc (giNE (giNE E)) m2) p2) a) := by
    intro a ha
    exact ⟨gskT_apB h2 (gskT_chk h2 hm2 hp2) ha,
      gskT_apB h2 (gskT_chk h2 (ginT_succ h2 hm2) hp2) ha,
      gsa14MonoAllAp (giNE (giNE E)) m2 p2 a I2,
      gsa14MonoAllAp_typed h2 hm2 hp2 ha hIH2⟩
  let w := gsa14StepMonoWitness h2 hp2 hx2 hR
  have e1 := gsa14ChkSuccStep h2 hm2 hp2 hx2
  have e2 := gsa14ChkSuccStep h2 (ginT_succ h2 hm2) hp2 hx2
  have hMono := ginConv h2 w.typed (gsa14MonoF_cong h2 e1 e2).symm
  have eN := gseWkSucc h1 (ginT_nat h1) hm1
    (gseWkSucc hE (ginT_nat hE) hm (.refl (ginT_succ hE hm)))
  have hBody := ginConv h2 hMono (gsa14MonoChk_fam.cong h2 hn2 hp2 hx2 eN (.refl hp2) (.refl hx2)).symm
  exact gsa14MonoAllIntro hE (ginT_succ hE hm) ⟨_, hBody⟩

/-- The literal dependent recursor proof term. -/
def gsa14MonoInd {G : Tm} (hG : GinT G Con) (n : Tm) : Tm :=
  giRec G (gseM gsa14MonoAll G) (gsa14MonoBase hG).val (gsa14MonoStep hG).val n

theorem gsa14MonoInd_typed {G n : Tm} (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gsa14MonoInd hG n) (TmS G (gsa14MonoAll G n)) :=
  gseInd gsa14MonoAll_fam hG (gsa14MonoBase hG).property (gsa14MonoStep hG).property hn

def gsa14MonoImpPf : Tm :=
  Examples.TT.lamTm Examples.TT.emp (giNatTy Examples.TT.emp)
    (gsa14MonoAll (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (gsa14MonoInd (ginT_NE ginT_emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))
def gsa14MonoImpTy : Tm :=
  Examples.TT.piTy Examples.TT.emp (giNatTy Examples.TT.emp)
    (gsa14MonoAll (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))

theorem gsa14MonoImpPf_typed : GinT gsa14MonoImpPf (TmS Examples.TT.emp gsa14MonoImpTy) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (gsa14MonoAll_fam.ty (ginT_NE ginT_emp) (ginT_qN ginT_emp))
    (gsa14MonoInd_typed (ginT_NE ginT_emp) (ginT_qN ginT_emp))

end Gat
end TreeCalculus
