/-
# Open substitution of the literal restricted numeric proof recognizer

Proof fuel, the fixed global syntax budget, and the original coded problem
are arbitrary open natural terms. The previous proof recognizer and the
separate term recognizer are transported beneath the actual binders.

* **`gsa14FragValidSub`**: the complete restricted numeric proof recognizer
  has an actual derivable substitution equation in all three inputs.

Not proved here. Numeric fragment soundness or arbitrary-code grammar
inversion.
-/
import TreeCalculus.GatSelfAcceptFragViews

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n m x n' m' x' : Tm}

theorem gsa14FragStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS d (giNatTy d))) (em : GinE (gsa14SN g d s m) m' (TmS g (giNatTy g))) :
    GinE (gsa14BSub (ginEH g) (ginEH d) (gslLL g d s) (gsa14FragStep d m))
      (gsa14FragStep g m') (TmS (ginEH g) (ginNB (ginEH g))) := by
  have hHg := gslT_EH hg
  have hHd := gslT_EH hd
  have hKg := ginT_NE hHg
  have hKd := ginT_NE hHd
  have hLL := gslT_LL hg hd hs
  have hκ := gslT_LN hHg hHd hLL
  have hM := gskT_chkP hd hm
  have eM := (gsa14OpenChkP hg hd hs hm).trans (gsa14ChkPCong hg em)
  have eBody := (gsa14FragStep_rel (gsa14RelOpen hKg hKd hκ)
    (termOK := gsa14MonTOKI (ginEK d) (gskChkP d m))
    (ft := fun _ => gsa14MonTOKI (ginEK g) (gskChkP g m'))
    (r := gskApB (ginEK d) (gskChkR d)) (fr := fun _ => gskApB (ginEK g) (gskChkR g))
    (fx := fun _ => ginEB g)
    (fun ha => ⟨gsa14MonTOK_typed hKd hM ha.1, gsa14MonTOKSub hKg hKd hκ hM ha.1 eM ha.2⟩)
    (fun ha => ⟨gskT_apB hKd (gskT_chkR hd) ha.1,
      (gslAplSubNB hKg hKd hκ (gskT_chkR hd) ha.1).trans
        (gslCongApl hKg (gslS_rpSub hg hd hs) ha.2 (gslT_subN hKg hKd hκ ha.1))⟩)
    ⟨gslT_EB hd, gslS_qLift hHg hHd hLL⟩).2
  exact (gslS_lamSub hHg hHd hLL (gsa14FragBody_typed hd hm)).trans (gslCongLam hHg eBody)

/-- Every argument remains open in this actual recursive substitution equation. -/
theorem gsa14FragValidSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hm : GinT m (TmS d (giNatTy d))) (hx : GinT x (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (em : GinE (gsa14SN g d s m) m' (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14FragValidI d n m x)) (gsa14FragValidI g n' m' x') (TmS g (ginBo g)) := by
  have hK := ginT_NE (gslT_EH hd)
  have hb := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hst := ginT_lam (gslT_EH hd) (ginT_nat (gslT_EH hd)) (ginT_bool hK) (gsa14FragBody_typed hd hm)
  have hrec := ginT_recC ginNB ginT_NB ginNBSub hd hb hst hn
  have er := (gslS_recSub hg hd hs hb hst hn).trans
    (gslCongRec ginNB ginT_NB ginNBSub hg (gsa14OpenChkBase hg hd hs)
      (gsa14FragStepSub hg hd hs hm em) en (gslT_subN hg hd hs hn))
  exact (gslAplSubNB hg hd hs hrec hx).trans (gslCongApl hg er ex (gslT_subN hg hd hs hx))

end
end Gat
end TreeCalculus
