/-
# Open substitution for the actual syntax recognizer and word decoder

Both recursors are transported through their literal binders. Every target
argument is an arbitrary open natural term, without a numeral assumption.
These equations provide the family laws needed by internal soundness motives.

* **`gsa14MonTOKSub`**: substitution of the literal original-code recognizer.
* **`gsa14WordDecSub`**: substitution of the literal original-code decoder,
  including its arbitrary suffix argument.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordDecode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n t z n' t' z' : Tm}

theorem gsa14MonTOKStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14BSub (ginEH g) (ginEH d) (gslLL g d s) (gsa14MonTStep d))
      (gsa14MonTStep g) (TmS (ginEH g) (ginNB (ginEH g))) := by
  have hHg := gslT_EH hg
  have hHd := gslT_EH hd
  have hKg := ginT_NE hHg
  have hKd := ginT_NE hHd
  have hLL := gslT_LL hg hd hs
  have hκ := gslT_LN hHg hHd hLL
  have eBody := (gsa14MonTStep_rel (gsa14RelOpen hKg hKd hκ)
    (r := gskApB (ginEK d) (gskChkR d)) (fr := fun _ => gskApB (ginEK g) (gskChkR g))
    (ft := fun _ => ginEB g)
    (fun ha => ⟨gskT_apB hKd (gskT_chkR hd) ha.1,
      (gslAplSubNB hKg hKd hκ (gskT_chkR hd) ha.1).trans
        (gslCongApl hKg (gslS_rpSub hg hd hs) ha.2 (gslT_subN hKg hKd hκ ha.1))⟩)
    ⟨gslT_EB hd, gslS_qLift hHg hHd hLL⟩).2
  exact (gslS_lamSub hHg hHd hLL (gsa14MonTBody_typed hd)).trans (gslCongLam hHg eBody)

/-- The original syntax recognizer respects arbitrary open reindexing. -/
theorem gsa14MonTOKSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14MonTOKI d n t)) (gsa14MonTOKI g n' t') (TmS g (ginBo g)) := by
  have hbase := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hstep := ginT_lam (gslT_EH hd) (ginT_nat (gslT_EH hd))
    (ginT_bool (ginT_NE (gslT_EH hd))) (gsa14MonTBody_typed hd)
  have hrec := ginT_recC ginNB ginT_NB ginNBSub hd hbase hstep hn
  have er := (gslS_recSub hg hd hs hbase hstep hn).trans
    (gslCongRec ginNB ginT_NB ginNBSub hg (gsa14OpenChkBase hg hd hs)
      (gsa14MonTOKStepSub hg hd hs) en (gslT_subN hg hd hs hn))
  exact (gslAplSubNB hg hd hs hrec ht).trans (gslCongApl hg er et (gslT_subN hg hd hs ht))

theorem gsa14WordDecBaseSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14NSub g d s (gsa14WordDecBase d)) (gsa14WordDecBase g) (TmS g (gskNN g)) := by
  have hG := ginT_NE hg
  have hD := ginT_NE hd
  exact (gsa14NLamSub hg hd hs (gskT_R hD (ginT_qN hd))).trans
    (gsa14NLamCong hg (gsa14OR hG hD (gslT_LN hg hd hs) (ginT_qN hd) (gslS_qLift hg hd hs)))

theorem gsa14WordDecStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) (gsa14WordDecStep d))
      (gsa14WordDecStep g) (TmS (gskH g) (gskNN (gskH g))) := by
  have hG := gskT_K hg
  have hD := gskT_K hd
  have hκ := gsa14NLLNT hg hd hs
  have eBody := (gsa14WordStep_rel (gsa14RelOpen hG hD hκ)
    (ifC := gskIfN (gskK g)) (dblC := ginDblI (gskK g)) (succC := giSucc (gskK g))
    (r := gskApN (gskK d) (gskRv d)) (fr := fun _ => gskApN (gskK g) (gskRv g))
    (fu := fun _ => gskLv g)
    (fun hb ha hc => ⟨gskT_ifN hD hb.1 ha.1 hc.1,
      gsa14OIfN hG hD hκ ha.1 hc.1 hb.1 ha.2 hc.2 hb.2⟩)
    (fun ha => ⟨ginT_dbl hD ha.1, gsa14ODbl hG hD hκ ha.1 ha.2⟩)
    (fun ha => ⟨ginT_succ hD ha.1, gsa14OSucc hG hD hκ ha.1 ha.2⟩)
    (fun ha => ⟨gskT_apN hD (gskT_Rv hd) ha.1,
      (gsa14NAplSub hG hD hκ (gskT_Rv hd) ha.1).trans
        (gsa14NAplCong hG (gsa14OpenRv hg hd hs) ha.2 (gslT_subN hG hD hκ ha.1))⟩)
    ⟨gskT_Lv hd, gsa14OpenLv hg hd hs⟩).2
  exact (gsa14NLamSub (gskT_H hg) (gskT_H hd) (gsa14NLLT hg hd hs)
    (gsa14WordDecBody_typed hd)).trans (gsa14NLamCong (gskT_H hg) eBody)

/-- The literal word decoder respects all three arbitrary open arguments. -/
theorem gsa14WordDecSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d))) (hz : GinT z (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g)))
    (ez : GinE (gsa14SN g d s z) z' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14WordDecI d n t z)) (gsa14WordDecI g n' t' z') (TmS g (giNatTy g)) := by
  have hb := gsa14WordDecBase_typed hd
  have hst := gsa14WordDecStep_typed hd
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd hb hst hn
  have er := (gsa14NRecSub hg hd hs hb hst hn).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (gsa14WordDecBaseSub hg hd hs)
      (gsa14WordDecStepSub hg hd hs) en (gslT_subN hg hd hs hn))
  exact (gsa14NAplSub hg hd hs hrec (gskT_pair hd ht hz)).trans
    (gsa14NAplCong hg er (gsa14OPair hg hd hs ht hz et ez) (gslT_subN hg hd hs (gskT_pair hd ht hz)))

end
end Gat
end TreeCalculus
