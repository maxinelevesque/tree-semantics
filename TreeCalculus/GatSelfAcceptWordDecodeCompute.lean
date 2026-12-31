/-
# Object computation for the literal ordered-word decoder

All numeric inputs, including malformed original syntax codes, are handled
by derivable equations of `giPres`. No denotational equality supplies a
substitution or beta equation.

* **`gsa14WordDecCompute`**: the actual internal decoder computes its
  specified numeric recursion on arbitrary derivably numeral-valued inputs.

Not proved here. Faithfulness on recognized original syntax codes, a
numeric proof-grammar checker, or uniform internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordDecode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n t z f : Tm} {N T Z : Nat}

/-- The base lambda returns exactly the input pair's suffix. -/
theorem gsa14WordDecBaseCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    gsa14NRun g (gsa14NSub g d s (gsa14WordDecBase d)) (gsa14WordDecG 0) := by
  intro u i hu eu
  have hN := ginT_NE hd
  have hG := ginT_NE hg
  have hq := ginT_qN hd
  have hsg := ginT_sgN hg hu
  have hl := gslT_LN hg hd hs
  have hκ := ginT_comp hg hG hN hsg hl
  have eq := (gsa14NComp hg hN hl hq hu).symm.trans
    ((ginConvEq hg (gslCongTmSub hg hG (ginT_nat hG) hsg (gslS_qLift hg hd hs))
      (ginNatSub hg hG hsg)).trans (ginS_qN hg hu))
  exact (gsa14NSubLamApp hg hd hs (gskT_R hN hq) hu).trans
    (gsa14CR hg hN hκ hq (eq.trans eu))

/-- One actual recursive stage computes from the previous function's equations. -/
theorem gsa14WordDecStepCompute (hd : GinT d Con) (hg : GinT g Con) (hs : GinT s (Sub g d))
    (k : Nat) (hf : GinT f (TmS g (gskNN g))) (hr : gsa14NRun g f (gsa14WordDecG k)) :
    gsa14NRun g (gsa14NSub g (gskH d) (gsa14NAtStep g d s (giNum g k) f) (gsa14WordDecStep d))
      (gsa14WordDecG (k + 1)) := by
  intro u i hu eu
  have hK := gskT_K hd
  have hρ := gsa14NAtStepT hg hd hs (ginT_num hg k) hf
  have hκ := gsa14NBodyAtT hg hd hs (ginT_num hg k) hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, giZero d, giNum g k, f, u]
      [g, d, s, giZero d, giNum g k, f, u] gsa14NBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons (ginT_zero hd) (.argsCons (ginT_num hg k)
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eLv := (ginStepInst gsa14NLvAt_c _ hargs).trans eu
  have eRv := ginStepInst gsa14NRvAt_c _ hargs
  have eBody := (gsa14WordStep_rel (gsa14RelCompute hg hK hκ)
    (ifC := fun (b : Bool) (a c : Nat) => cond b a c)
    (dblC := fun (a : Nat) => 2 * a) (succC := fun (a : Nat) => a + 1)
    (r := gskApN (gskK d) (gskRv d)) (fr := fun _ => gsa14WordDecG k) (fu := fun _ => i)
    (fun hb ha hc => ⟨gskT_ifN hK hb.1 ha.1 hc.1,
      gsa14CIfN hg hK hκ ha.1 hc.1 hb.1 _ ha.2 hc.2 hb.2⟩)
    (fun ha => ⟨ginT_dbl hK ha.1, gsa14CDbl hg hK hκ ha.1 ha.2⟩)
    (fun ha => ⟨ginT_succ hK ha.1, gsa14CSucc hg hK hκ ha.1 ha.2⟩)
    (fun ha => by
      have hAs := gslT_subN hg hK hκ ha.1
      refine ⟨gskT_apN hK (gskT_Rv hd) ha.1, ?_⟩
      exact (gsa14NAplSub hg hK hκ (gskT_Rv hd) ha.1).trans
        ((gsa14NAplCong hg eRv (.refl hAs) hAs).trans (hr hAs ha.2))) ⟨gskT_Lv hd, eLv⟩).2
  exact (gsa14NSubLamApp hg (gskT_H hd) hρ (gsa14WordDecBody_typed hd) hu).trans eBody

/-- All-code numeral computation for the actual original-syntax word decoder. -/
theorem gsa14WordDecCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d))) (hz : GinT z (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) (giNum g N) (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g)))
    (ez : GinE (gsa14SN g d s z) (giNum g Z) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14WordDecI d n t z)) (giNum g (gsa14WordDecG N (ginPair T Z)))
      (TmS g (giNatTy g)) := by
  have hH := gskT_H hd
  have hbase := gsa14WordDecBase_typed hd
  have hstep := gsa14WordDecStep_typed hd
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd hbase hstep hn
  have hLL := gsa14NLLT hg hd hs
  have hz' := gsa14NSubT hg hd hs hbase
  have hs' := gsa14NSubT (gskT_H hg) hH hLL hstep
  have e1 := (gsa14NRecSub hg hd hs hbase hstep hn).trans
    ((gslCongRec gskNN gskT_NN gskNNSub hg (.refl hz') (.refl hs') en
      (gslT_subN hg hd hs hn)).trans (gsa14NIterSub hg hd hs hbase hstep N).symm)
  have hrun : gsa14NRun g (gsa14NSub g d s
      (gsa14NIter d (gsa14WordDecBase d) (gsa14WordDecStep d) N)) (gsa14WordDecG N) :=
    gsa14NIterCompute hd hbase hstep gsa14WordDecG (fun _ _ => True)
      (fun hG hS _ => gsa14WordDecBaseCompute hG hd hS)
      (fun k hG hS _ hF hR => gsa14WordDecStepCompute hd hG hS k hF hR) N hg hs trivial
  have hp := gskT_pair hd ht hz
  have hps := gslT_subN hg hd hs hp
  have ep := gsa14CPair hg hd hs ht hz et ez
  exact (gsa14NAplSub hg hd hs hrec hp).trans
    ((gsa14NAplCong hg e1 (.refl hps) hps).trans (hrun hps ep))

end
end Gat
end TreeCalculus
