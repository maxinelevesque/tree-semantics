/-
# The whole literal checker computes on all numeric inputs

Fuel induction uses the actual recursor, the literal substituted step, and
`GskRel` instantiated by derivable numeral/Boolean computation. The result
covers every numeric presentation and problem code, including malformed ones.

* **`gsa14ChkCompute`**: a substituted literal checker application computes
  exactly `gskChkG gskNice P N X` from derivable numeral values of its inputs.
* **`gsa14Accept`**: any derivation accepted by `check P J d` is accepted by
  the actual closed `gskChkF` at every numeral fuel greater than `gskHt d`.
* **`gsa14MonCtx`**, **`gsa14MonUnitMid`**, **`gsa14MonAssoc`**: the whole
  checker accepts a recursive context, a two-variable congruence/unit equation,
  and three-variable associativity, with concrete checked certificates.

Not proved here. One uniform internal monotonicity term for arbitrary
problems, or internal monoid-fragment soundness. Acceptance here is a Lean
schema constructing object equations, not a single internal proof term.
-/
import TreeCalculus.GatSelfAcceptFullBase
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s m f u p n x : Tm} {P N X : Nat}

/-- The whole checker step computes from a computing predecessor checker. -/
theorem gsa14ChkStepCompute (hd : GinT d Con) (hp : GinT p (TmS d (giNatTy d)))
    (hg : GinT g Con) (hs : GinT s (Sub g d))
    (ep : GinE (gsa14SN g d s p) (giNum g P) (TmS g (giNatTy g)))
    (k : Nat) (hf : GinT f (TmS g (ginNB g)))
    (hr : gsa14BRun g f (gskChkG gskNice P k)) :
    gsa14BRun g (gsa14BSub g (ginEH d) (gsa14BAtStep g d s (giNum g k) f) (gskChkStep d p))
      (gskChkG gskNice P (k + 1)) := by
  intro u i hu eu
  have hK := gsa14BKT hd
  have hρ := gsa14BAtStepT hg hd hs (ginT_num hg k) hf
  have hκ := gsa14BBodyAtT hg hd hs (ginT_num hg k) hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, p, giNum g k, f, u]
      [g, d, s, p, giNum g k, f, u] gsa14BBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons hp (.argsCons (ginT_num hg k)
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eP := (ginStepInst gsa14BUpAt_c _ hargs).trans ep
  have eX := (ginStepInst gsa14BLvAt_c _ hargs).trans eu
  have eR := ginStepInst gsa14BRvAt_c _ hargs
  have eBody := gsa14StepCompute hg hK hκ P i (gskChkG gskNice P k)
    (gskApB (ginEK d) (gskChkR d)) ⟨gskT_chkP hd hp, eP⟩ ⟨gslT_EB hd, eX⟩ (fun ha => by
      have hAs := gslT_subN hg hK hκ ha.1
      refine ⟨gskT_apB hK (gskT_chkR hd) ha.1, ?_⟩
      exact (gslAplSubNB hg hK hκ (gskT_chkR hd) ha.1).trans
        ((gslCongApl hg eR (.refl hAs) hAs).trans (hr hAs ha.2)))
  exact (gsa14SubLamApp hg (gslT_EH hd) hρ (gskT_chkBody hd hp) hu).trans eBody

/-- Complete all-code computation, including the actual symbolic fuel input. -/
theorem gsa14ChkCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hp : GinT p (TmS d (giNatTy d)))
    (hx : GinT x (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) (giNum g N) (TmS g (giNatTy g)))
    (ep : GinE (gsa14SN g d s p) (giNum g P) (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) (giNum g X) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gskApB d (gskChkI d n p) x))
      (ginBLit g (gskChkG gskNice P N X)) (TmS g (ginBo g)) := by
  have hK := gsa14BKT hd
  have hbase := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hstep := ginT_lam (gslT_EH hd) (ginT_nat (gslT_EH hd)) (ginT_bool hK) (gskT_chkBody hd hp)
  have hLL := gslT_LL hg hd hs
  have hz' := gsa14BSubT hg hd hs hbase
  have hs' := gsa14BSubT (gslT_EH hg) (gslT_EH hd) hLL hstep
  have e1 := (gslS_recSub hg hd hs hbase hstep hn).trans
    ((gslCongRec ginNB ginT_NB ginNBSub hg (.refl hz') (.refl hs') en (gslT_subN hg hd hs hn)).trans
      (gsa14BIterSub hg hd hs hbase hstep N).symm)
  have hrun : gsa14BRun g (gsa14BSub g d s
      (gsa14BIter d (gskChkBase d) (gskChkStep d p) N)) (gskChkG gskNice P N) :=
    gsa14BIterCompute hd hbase hstep (fun k => gskChkG gskNice P k)
    (fun h σ => GinE (gsa14SN h d σ p) (giNum h P) (TmS h (giNatTy h)))
    (fun hG hS _ => gsa14BBaseCompute hG hd hS)
    (fun k hG hS eP hF hR => gsa14ChkStepCompute hd hp hG hS eP k hF hR) N hg hs ep
  have hxs := gslT_subN hg hd hs hx
  exact (gslAplSubNB hg hd hs (gskT_chk hd hn hp) hx).trans
    ((gslCongApl hg e1 (.refl hxs) hxs).trans (hrun hxs ex))

end

/-- The actual closed checker computes on every triple of numeric inputs. -/
theorem gsa14WholeCompute (n p x : Nat) :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp n) (giNum Examples.TT.emp p) (giNum Examples.TT.emp x))
      (ginBLit Examples.TT.emp (gskChkG gskNice p n x)) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hn := ginT_num ginT_emp n
  have hp := ginT_num ginT_emp p
  have hx := ginT_num ginT_emp x
  have hargs : Derivable giPres (.args []
      [giNum Examples.TT.emp n, giNum Examples.TT.emp p, giNum Examples.TT.emp x]
      [giNum Examples.TT.emp n, giNum Examples.TT.emp p, giNum Examples.TT.emp x] gsa14ArgCtx) :=
    .argsCons hn (.argsCons hp (.argsCons hx (.argsNil .teleNil)))
  exact (gsa14WholeBeta hn hp hx).trans
    (gsa14ChkCompute ginT_emp ginT_G3 (gsa14Args3T hn hp hx) ginT_V3a ginT_V3b ginT_V3c
      (ginStepInst gsa14ArgA_c _ hargs) (ginStepInst gsa14ArgB_c _ hargs) (ginStepInst gsa14ArgC_c _ hargs))

/-- Accepted external derivations give actual whole-closed-checker equations. -/
theorem gsa14Accept (P : Pres) (J : Judgement) (d : Deriv) (n : Nat)
    (hcheck : check P J d = true) (hn : gskHt d < n) :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp n) (giNum Examples.TT.emp (gskCodePres P))
      (giNum Examples.TT.emp (gskProb J d)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have e := gsa14WholeCompute n (gskCodePres P) (gskProb J d)
  rw [gskChk_code P d J n hn, hcheck] at e
  exact e

/-- Every derivable judgement has a concrete accepted-code equation. -/
theorem gsa14AcceptDerivable {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ d : Deriv, GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp (gskHt d + 1))
      (giNum Examples.TT.emp (gskCodePres P)) (giNum Examples.TT.emp (gskProb J d)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  obtain ⟨d, hd⟩ := check_complete h
  exact ⟨d, gsa14Accept P J d (gskHt d + 1) hd (Nat.lt_succ_self _)⟩

/-- The concrete recursive two-variable monoid context certificate is accepted. -/
theorem gsa14MonCtxCheck : check Examples.Mon.pres (.tele [] [Examples.Mon.M, Examples.Mon.M])
    Examples.Mon.dCtx2 = true := by decide +kernel

theorem gsa14MonCtx :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp (gskHt Examples.Mon.dCtx2 + 1))
      (giNum Examples.TT.emp (gskCodePres Examples.Mon.pres))
      (giNum Examples.TT.emp (gskProb (.tele [] [Examples.Mon.M, Examples.Mon.M]) Examples.Mon.dCtx2)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14Accept _ _ _ _ gsa14MonCtxCheck (Nat.lt_succ_self _)

/-- A nontrivial open two-variable congruence/unit equation accepted by the whole checker. -/
theorem gsa14MonUnitMid :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp (gskHt Examples.Mon.unitMid + 1))
      (giNum Examples.TT.emp (gskCodePres Examples.Mon.pres))
      (giNum Examples.TT.emp (gskProb
        (.tmEq [Examples.Mon.M, Examples.Mon.M]
          (Examples.Mon.mul (Examples.Mon.mul (v 0) Examples.Mon.e) (v 1))
          (Examples.Mon.mul (v 0) (v 1)) Examples.Mon.M) Examples.Mon.unitMid)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14Accept _ _ _ _ Examples.Mon.unitMid_check (Nat.lt_succ_self _)

/-- The whole checker also accepts open associativity in the reverse direction. -/
theorem gsa14MonAssoc :
    let d := Deriv.symm (axD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M] 5 [v 0, v 1, v 2])
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp (gskHt d + 1))
      (giNum Examples.TT.emp (gskCodePres Examples.Mon.pres))
      (giNum Examples.TT.emp (gskProb
        (.tmEq [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M]
          (Examples.Mon.mul (v 0) (Examples.Mon.mul (v 1) (v 2)))
          (Examples.Mon.mul (Examples.Mon.mul (v 0) (v 1)) (v 2)) Examples.Mon.M) d)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14Accept _ _ _ _ Examples.Mon.assoc_symm_check (Nat.lt_succ_self _)

end Gat
end TreeCalculus
