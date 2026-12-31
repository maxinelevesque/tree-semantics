/-
# Actual numeric computation of the restricted term recognizer

The literal Boolean function recursor and its substituted step are handled
by object equations. Every numeric code, including malformed codes, receives
the actual result of the precisely specified grammar recognizer.

* **`gsa14MonTOKCompute`**: the actual internal recognizer computes exactly
  `gsa14MonTOKG` on arbitrary derivably numeral-valued fuel and syntax inputs.

Not proved here. Completeness on monoid syntax, the internal word decoder,
or internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptMonSyntax

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n t f : Tm} {N T : Nat}

theorem gsa14MonTOKStepCompute (hd : GinT d Con) (hg : GinT g Con) (hs : GinT s (Sub g d))
    (k : Nat) (hf : GinT f (TmS g (ginNB g))) (hr : gsa14BRun g f (gsa14MonTOKG k)) :
    gsa14BRun g (gsa14BSub g (ginEH d) (gsa14BAtStep g d s (giNum g k) f) (gsa14MonTStep d))
      (gsa14MonTOKG (k + 1)) := by
  intro u i hu eu
  have hK := ginT_NE (gslT_EH hd)
  have hρ := gsa14BAtStepT hg hd hs (ginT_num hg k) hf
  have hκ := gsa14BBodyAtT hg hd hs (ginT_num hg k) hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, giZero d, giNum g k, f, u]
      [g, d, s, giZero d, giNum g k, f, u] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons (ginT_zero hd) (.argsCons (ginT_num hg k)
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eX := (ginStepInst gsa14BLvAt_c _ hargs).trans eu
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := (gsa14MonTStep_rel (gsa14RelCompute hg hK hκ)
    (r := gskApB (ginEK d) (gskChkR d)) (fr := fun _ => gsa14MonTOKG k) (ft := fun _ => i)
    (fun ha => by
      have hAs := gslT_subN hg hK hκ ha.1
      refine ⟨gskT_apB hK (gskT_chkR hd) ha.1, ?_⟩
      exact (gslAplSubNB hg hK hκ (gskT_chkR hd) ha.1).trans
        ((gslCongApl hg eR (.refl hAs) hAs).trans (hr hAs ha.2))) ⟨gslT_EB hd, eX⟩).2
  exact (gsa14SubLamApp hg (gslT_EH hd) hρ (gsa14MonTBody_typed hd) hu).trans eBody

/-- Derivable all-code numeral computation of the actual numeric syntax recognizer. -/
theorem gsa14MonTOKCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) (giNum g N) (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14MonTOKI d n t)) (ginBLit g (gsa14MonTOKG N T)) (TmS g (ginBo g)) := by
  have hH := gslT_EH hd
  have hK := ginT_NE hH
  have hbase := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hstep := ginT_lam hH (ginT_nat hH) (ginT_bool hK) (gsa14MonTBody_typed hd)
  have hrec := ginT_recC ginNB ginT_NB ginNBSub hd hbase hstep hn
  have hLL := gslT_LL hg hd hs
  have hz' := gsa14BSubT hg hd hs hbase
  have hs' := gsa14BSubT (gslT_EH hg) hH hLL hstep
  have e1 := (gslS_recSub hg hd hs hbase hstep hn).trans
    ((gslCongRec ginNB ginT_NB ginNBSub hg (.refl hz') (.refl hs') en (gslT_subN hg hd hs hn)).trans
      (gsa14BIterSub hg hd hs hbase hstep N).symm)
  have hrun : gsa14BRun g (gsa14BSub g d s
      (gsa14BIter d (gskChkBase d) (gsa14MonTStep d) N)) (gsa14MonTOKG N) :=
    gsa14BIterCompute hd hbase hstep gsa14MonTOKG (fun _ _ => True)
      (fun hG hS _ => gsa14BBaseCompute hG hd hS)
      (fun k hG hS _ hF hR => gsa14MonTOKStepCompute hd hG hS k hF hR) N hg hs trivial
  have hts := gslT_subN hg hd hs ht
  exact (gslAplSubNB hg hd hs hrec ht).trans
    ((gslCongApl hg e1 (.refl hts) hts).trans (hrun hts et))

end
end Gat
end TreeCalculus
