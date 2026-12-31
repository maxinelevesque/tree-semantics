/-
# Actual open recursion equations of the numeric certificate grammar

The global syntax budget remains an arbitrary open parameter beneath the
recognizer's three actual binders. The recursive proof fuel is unfolded by
the object natural-number computation rules.

* **`gsa14FragValidZero`**, **`gsa14FragValidSucc`**: actual derivable
  equations of the complete restricted numeric certificate recognizer.

Not proved here. Uniform internal numeric certificate soundness or
arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragOpen

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14FragFun (g n m : Tm) : Tm :=
  giRec g (ginNB (giNE g)) (gskChkBase g) (gsa14FragStep g m) n

section
variable {g n m x : Tm}

theorem gsa14FragFun_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) : GinT (gsa14FragFun g n m) (TmS g (ginNB g)) :=
  ginT_recC ginNB ginT_NB ginNBSub hg
    (ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_false (ginT_NE hg)))
    (ginT_lam (gslT_EH hg) (ginT_nat (gslT_EH hg)) (ginT_bool (ginT_NE (gslT_EH hg)))
      (gsa14FragBody_typed hg hm)) hn

theorem gsa14FragValidZero (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gsa14FragValidI g (giZero g) m x) (ginFf g) (TmS g (ginBo g)) := by
  have hN := ginT_NE hg
  have hb := ginT_lam hg (ginT_nat hg) (ginT_bool hN) (ginT_false hN)
  have hs := ginT_lam (gslT_EH hg) (ginT_nat (gslT_EH hg)) (ginT_bool (ginT_NE (gslT_EH hg)))
    (gsa14FragBody_typed hg hm)
  have e0 := gslCongApl hg (gslS_recZero hg hb hs) (.refl hx) hx
  have eb := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hN) (ginT_false hN) hx)
    (ginBoolSub hg hN (ginT_sgN hg hx))
  exact e0.trans (eb.trans (gslS_falseSub hg hN (ginT_sgN hg hx)))

theorem gsa14FragValidSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gsa14FragValidI g (giSucc g n) m x)
      (gsa14FragStepA (gskAlgT g) (gsa14MonTOKI g m) (gsa14FragValidI g n m) x) (TmS g (ginBo g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gslT_EH hg
  have hK := ginT_NE hH
  have hF := gsa14FragFun_typed hg hn hm
  have hb := ginT_lam hg (ginT_nat hg) (ginT_bool (ginT_NE hg)) (ginT_false (ginT_NE hg))
  have hStep := ginT_lam hH (ginT_nat hH) (ginT_bool hK) (gsa14FragBody_typed hg hm)
  let τ := pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (gsa14FragFun g n m)
  have hτ : GinT τ (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gslT_LL hg hg hId
  have eSub := ginConvEq hg
    (gslCongTmSub hg hH (ginT_NB hH) hτ
      (gsa14FragStepSub hg hg hId hm (gsa14TmId hg (ginT_nat hg) hm)))
    (ginNBSub hg hH hτ)
  have eAt := (gsa14BComp2 hg hH hH hτ hLL hStep).symm.trans eSub
  have e1 := (gslS_recSucc hg hb hStep hn).trans eAt.symm
  have hAt := gsa14BAtStepT hg hg hId hn hF
  have hκ := gsa14BBodyAtT hg hg hId hn hF hx
  have hargs : Derivable giPres (.args [] [g, g, idS g, m, n, gsa14FragFun g n m, x]
      [g, g, idS g, m, n, gsa14FragFun g n m, x] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hg (.argsCons hId (.argsCons hm (.argsCons hn
      (.argsCons hF (.argsCons hx (.argsNil .teleNil)))))))
  have eM := (ginStepInst gsa14BUpAt_c _ hargs).trans (gsa14TmId hg (ginT_nat hg) hm)
  have eX := ginStepInst gsa14BLvAt_c _ hargs
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := (gsa14FragStep_rel (gsa14RelOpen hg hK hκ)
    (termOK := gsa14MonTOKI (ginEK g) (gskChkP g m)) (ft := fun _ => gsa14MonTOKI g m)
    (r := gskApB (ginEK g) (gskChkR g)) (fr := fun _ => gsa14FragValidI g n m) (fx := fun _ => x)
    (fun ha => ⟨gsa14MonTOK_typed hK (gskT_chkP hg hm) ha.1,
      gsa14MonTOKSub hg hK hκ (gskT_chkP hg hm) ha.1 eM ha.2⟩)
    (fun ha => ⟨gskT_apB hK (gskT_chkR hg) ha.1,
      (gslAplSubNB hg hK hκ (gskT_chkR hg) ha.1).trans
        (gslCongApl hg eR ha.2 (gslT_subN hg hK hκ ha.1))⟩) ⟨gslT_EB hg, eX⟩).2
  exact (gslCongApl hg e1 (.refl hx) hx).trans
    ((gsa14SubLamApp hg hH hAt (gsa14FragBody_typed hg hm) hx).trans eBody)

end
end Gat
end TreeCalculus
