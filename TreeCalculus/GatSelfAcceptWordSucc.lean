/-
# Open recursion equations for syntax recognition and ordered-word decoding

Fuel remains an arbitrary open natural term. The equations below transport
the actual recursive predecessor functions beneath the literal lambda
binders, using only derivations in `giPres`.

* **`gsa14MonTOKSucc`**: the original-code syntax recognizer unfolds at
  successor fuel to its exact syntactic step.
* **`gsa14WordDecSucc`**: the original-code word decoder unfolds at successor
  fuel to its exact pair/suffix decoding step.

Not proved here. Internal fuel stability of the decoder, or soundness of
accepted numeric fragment certificates.
-/
import TreeCalculus.GatSelfAcceptWordOpen

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14MonTFun (g n : Tm) : Tm :=
  giRec g (ginNB (giNE g)) (gskChkBase g) (gsa14MonTStep g) n
def gsa14WordFun (g n : Tm) : Tm :=
  giRec g (gskNN (giNE g)) (gsa14WordDecBase g) (gsa14WordDecStep g) n

section
variable {g d s n t z m f u : Tm}

theorem gsa14MonTFun_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14MonTFun g n) (TmS g (ginNB g)) :=
  ginT_recC ginNB ginT_NB ginNBSub hg
    (ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_false (ginT_NE hg)))
    (ginT_lam (gslT_EH hg) (ginT_nat (gslT_EH hg)) (ginT_bool (ginT_NE (gslT_EH hg)))
      (gsa14MonTBody_typed hg)) hn

theorem gsa14WordFun_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gsa14WordFun g n) (TmS g (gskNN g)) :=
  ginT_recC gskNN gskT_NN gskNNSub hg (gsa14WordDecBase_typed hg) (gsa14WordDecStep_typed hg) hn

theorem gsa14MonTOKZero (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinE (gsa14MonTOKI g (giZero g) t) (ginFf g) (TmS g (ginBo g)) := by
  have hN := ginT_NE hg
  have hb := ginT_lam hg (ginT_nat hg) (ginT_bool hN) (ginT_false hN)
  have hs := ginT_lam (gslT_EH hg) (ginT_nat (gslT_EH hg)) (ginT_bool (ginT_NE (gslT_EH hg)))
    (gsa14MonTBody_typed hg)
  have e0 := gslCongApl hg (gslS_recZero hg hb hs) (.refl ht) ht
  have eb := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hN) (ginT_false hN) ht)
    (ginBoolSub hg hN (ginT_sgN hg ht))
  exact e0.trans (eb.trans (gslS_falseSub hg hN (ginT_sgN hg ht)))

/-- Actual open successor equation for the literal original-code recognizer. -/
theorem gsa14MonTOKSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) :
    GinE (gsa14MonTOKI g (giSucc g n) t)
      (gsa14MonTStepA (gskAlgT g) (gsa14MonTOKI g n) t) (TmS g (ginBo g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gslT_EH hg
  have hK := ginT_NE hH
  have hF := gsa14MonTFun_typed hg hn
  have hb := ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_false (ginT_NE hg))
  have hStep := ginT_lam hH (ginT_nat hH) (ginT_bool hK) (gsa14MonTBody_typed hg)
  let τ := pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (gsa14MonTFun g n)
  have hτ : GinT τ (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gslT_LL hg hg hId
  have eSub := ginConvEq hg (gslCongTmSub hg hH (ginT_NB hH) hτ (gsa14MonTOKStepSub hg hg hId))
    (ginNBSub hg hH hτ)
  have eAt := (gsa14BComp2 hg hH hH hτ hLL hStep).symm.trans eSub
  have e1 := (gslS_recSucc hg hb hStep hn).trans eAt.symm
  have hAt := gsa14BAtStepT hg hg hId hn hF
  have hκ := gsa14BBodyAtT hg hg hId hn hF ht
  have hargs : Derivable giPres (.args [] [g, g, idS g, giZero g, n, gsa14MonTFun g n, t]
      [g, g, idS g, giZero g, n, gsa14MonTFun g n, t] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hg (.argsCons hId (.argsCons (ginT_zero hg) (.argsCons hn
      (.argsCons hF (.argsCons ht (.argsNil .teleNil)))))))
  have eX := ginStepInst gsa14BLvAt_c _ hargs
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := (gsa14MonTStep_rel (gsa14RelOpen hg hK hκ)
    (r := gskApB (ginEK g) (gskChkR g)) (fr := fun _ => gsa14MonTOKI g n) (ft := fun _ => t)
    (fun ha => ⟨gskT_apB hK (gskT_chkR hg) ha.1,
      (gslAplSubNB hg hK hκ (gskT_chkR hg) ha.1).trans
        (gslCongApl hg eR ha.2 (gslT_subN hg hK hκ ha.1))⟩) ⟨gslT_EB hg, eX⟩).2
  exact (gslCongApl hg e1 (.refl ht) ht).trans
    ((gsa14SubLamApp hg hH hAt (gsa14MonTBody_typed hg) ht).trans eBody)

/-- The actual substituted decoder step computes at arbitrary open predecessor data. -/
theorem gsa14WordDecAt (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (gskNN g)))
    (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14NSub g (gskH d) (gsa14NAtStep g d s m f) (gsa14WordDecStep d)) u)
      (gsa14WordStepA (gskAlgT g) (gskIfN g) (ginDblI g) (giSucc g) (gskApN g f) u)
      (TmS g (giNatTy g)) := by
  have hK := gskT_K hd
  have hAt := gsa14NAtStepT hg hd hs hm hf
  have hκ := gsa14NBodyAtT hg hd hs hm hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, giZero d, m, f, u]
      [g, d, s, giZero d, m, f, u] gsa14NBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons (ginT_zero hd) (.argsCons hm
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eX := ginStepInst gsa14NLvAt_c _ hargs
  have eR := ginStepInst gsa14NRvAt_c _ hargs
  have eBody := (gsa14WordStep_rel (gsa14RelOpen hg hK hκ)
    (ifC := gskIfN g) (dblC := ginDblI g) (succC := giSucc g)
    (r := gskApN (gskK d) (gskRv d)) (fr := fun _ => gskApN g f) (fu := fun _ => u)
    (fun hb ha hc => ⟨gskT_ifN hK hb.1 ha.1 hc.1,
      gsa14OIfN hg hK hκ ha.1 hc.1 hb.1 ha.2 hc.2 hb.2⟩)
    (fun ha => ⟨ginT_dbl hK ha.1, gsa14ODbl hg hK hκ ha.1 ha.2⟩)
    (fun ha => ⟨ginT_succ hK ha.1, gsa14OSucc hg hK hκ ha.1 ha.2⟩)
    (fun ha => ⟨gskT_apN hK (gskT_Rv hd) ha.1,
      (gsa14NAplSub hg hK hκ (gskT_Rv hd) ha.1).trans
        (gsa14NAplCong hg eR ha.2 (gslT_subN hg hK hκ ha.1))⟩) ⟨gskT_Lv hd, eX⟩).2
  exact (gsa14NSubLamApp hg (gskT_H hd) hAt (gsa14WordDecBody_typed hd) hu).trans eBody

/-- Actual open successor equation for the literal paired-code/suffix decoder. -/
theorem gsa14WordDecSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinE (gsa14WordDecI g (giSucc g n) t z)
      (gsa14WordStepA (gskAlgT g) (gskIfN g) (ginDblI g) (giSucc g)
        (gskApN g (gsa14WordFun g n)) (gskPairI g t z)) (TmS g (giNatTy g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gskT_H hg
  have hF := gsa14WordFun_typed hg hn
  have hStep := gsa14WordDecStep_typed hg
  let τ := pair g (giNE g) (gskNN (giNE g)) (giSgN g n) (gsa14WordFun g n)
  have hτ : GinT τ (Sub g (gskH g)) :=
    ginT_pair hg (ginT_NE hg) (gskT_NN (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (gskNNSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gsa14NLLT hg hg hId
  have eSub := ginConvEq hg (gslCongTmSub hg hH (gskT_NN hH) hτ (gsa14WordDecStepSub hg hg hId))
    (gskNNSub hg hH hτ)
  have eAt := (gsa14NComp2 hg hH hH hτ hLL hStep).symm.trans eSub
  have e1 := (gsa14NRecSucc hg (gsa14WordDecBase_typed hg) hStep hn).trans eAt.symm
  have hp := gskT_pair hg ht hz
  exact (gsa14NAplCong hg e1 (.refl hp) hp).trans (gsa14WordDecAt hg hg hId hn hF hp)

end
end Gat
end TreeCalculus
