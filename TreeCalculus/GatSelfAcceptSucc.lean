/-
# The open successor checker is its actual positive dispatch step

This equation uses the literal recursor successor rule, lambda beta, and the
whole-step substitution relation. All fuel/presentation/problem arguments
remain arbitrary open natural terms.

* **`gsa14ChkSuccStep`**: `chk (succ n) p · x` is derivably equal to the
  actual `gskStepA` using `chk n p` for its recursive calls.

Not proved here. The complete uniform internal monotonicity term or internal
monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptMonoFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- An actual open equation of the whole checker, with no numeral hypotheses. -/
theorem gsa14ChkSuccStep {g n p x : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hp : GinT p (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApB g (gskChkI g (giSucc g n) p) x)
      (gskStepA (gskAlgT g) p (gskApB g (gskChkI g n p)) x) (TmS g (ginBo g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gslT_EH hg
  have hK := ginT_NE hH
  have hF := gskT_chk hg hn hp
  have hStep := ginT_lam hH (ginT_nat hH) (ginT_bool hK) (gskT_chkBody hg hp)
  let τ := pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (gskChkI g n p)
  have hτ : GinT τ (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gslT_LL hg hg hId
  have eStep := gsa14OpenChkStep hg hg hId hp (gsa14TmId hg (ginT_nat hg) hp)
  have eSub := ginConvEq hg (gslCongTmSub hg hH (ginT_NB hH) hτ eStep) (ginNBSub hg hH hτ)
  have eComp := gsa14BComp2 hg hH hH hτ hLL hStep
  have eAt := eComp.symm.trans eSub
  have e1 := (gsk2_chkSucc hg hp hn).trans eAt.symm
  have hAt := gsa14BAtStepT hg hg hId hn hF
  have hκ := gsa14BBodyAtT hg hg hId hn hF hx
  have hargs : Derivable giPres (.args [] [g, g, idS g, p, n, gskChkI g n p, x]
      [g, g, idS g, p, n, gskChkI g n p, x] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hg (.argsCons hId (.argsCons hp (.argsCons hn
      (.argsCons hF (.argsCons hx (.argsNil .teleNil)))))))
  have eP := (ginStepInst gsa14BUpAt_c _ hargs).trans (gsa14TmId hg (ginT_nat hg) hp)
  have eX := ginStepInst gsa14BLvAt_c _ hargs
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := gsa14StepSub hg hK hκ (gskT_chkP hg hp) (gslT_EB hg) eP eX
    (r := gskApB (ginEK g) (gskChkR g)) (r' := gskApB g (gskChkI g n p))
    (fun ha ea => ⟨gskT_apB hK (gskT_chkR hg) ha,
      (gslAplSubNB hg hK hκ (gskT_chkR hg) ha).trans
        (gslCongApl hg eR ea (gslT_subN hg hK hκ ha))⟩)
  exact (gslCongApl hg e1 (.refl hx) hx).trans
    ((gsa14SubLamApp hg hH hAt (gskT_chkBody hg hp) hx).trans eBody)

end Gat
end TreeCalculus
