/-
# Literal append computation under arbitrary internal substitutions

The append primitive's natural-valued function recursion is instantiated with
actual numeral-computation equations. All inputs are allowed as numeric codes,
including malformed lists.

* **`gsa14AppCompute`**: if `l[σ] = numeral L` and `a[σ] = numeral A`, then
  `(gskAppI l a)[σ] = numeral (gskAppc gskNice L A)` is derivable in `giPres`.

Not proved here. The coded-substitution primitive computations, the full
numeric `GskRel`, or the all-code checker computation schema.
-/
import TreeCalculus.GatSelfAcceptAppBase

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s m f u a l : Tm} {A L : Nat}

/-- The literal append step maps a computing predecessor to the next stage. -/
theorem gsa14AppStepCompute (hd : GinT d Con) (ha : GinT a (TmS d (giNatTy d)))
    (hg : GinT g Con) (hs : GinT s (Sub g d))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g)))
    (k : Nat) (hf : GinT f (TmS g (gskNN g)))
    (hr : gsa14NRun g f (gskAppG gskNice A k)) :
    gsa14NRun g (gsa14NSub g (gskH d) (gsa14NAtStep g d s (giNum g k) f) (gskAppStep d a))
      (gskAppG gskNice A (k + 1)) := by
  intro u i hu eu
  have hK := gskT_K hd
  have hUp := gskT_Up hd ha
  have hRv := gskT_Rv hd
  have hLv := gskT_Lv hd
  have hHd := ginT_hd hK hLv
  have hTl := ginT_tl hK hLv
  have hRec := gskT_apN hK hRv hTl
  have hP0 := gskT_pair hK hUp (ginT_zero hK)
  have hP1 := gskT_pair hK hHd hRec
  have hbody := gskT_ifN hK (ginT_isZero hK hLv) (ginT_succ hK hP0) (ginT_succ hK hP1)
  have hρ := gsa14NAtStepT hg hd hs (ginT_num hg k) hf
  have hκ := gsa14NBodyAtT hg hd hs (ginT_num hg k) hf hu
  have hargs : Derivable giPres (.args [] [g, d, s, a, giNum g k, f, u]
      [g, d, s, a, giNum g k, f, u] gsa14NBodyCtx) :=
    .argsCons hg (.argsCons hd (.argsCons hs (.argsCons ha (.argsCons (ginT_num hg k)
      (.argsCons hf (.argsCons hu (.argsNil .teleNil)))))))
  have eUp := (ginStepInst gsa14NUpAt_c _ hargs).trans ea
  have eLv := (ginStepInst gsa14NLvAt_c _ hargs).trans eu
  have eRv := ginStepInst gsa14NRvAt_c _ hargs
  have eHd := gsa14CHd hg hK hκ hLv eLv
  have eTl := gsa14CTl hg hK hκ hLv eLv
  have htls := gslT_subN hg hK hκ hTl
  have eRec := (gsa14NAplSub hg hK hκ hRv hTl).trans
    ((gsa14NAplCong hg eRv (.refl htls) htls).trans (hr htls eTl))
  have eP0 := gsa14CPair (j := 0) hg hK hκ hUp (ginT_zero hK) eUp (ginZeroSub hg hK hκ)
  have eP1 := gsa14CPair hg hK hκ hHd hRec eHd eRec
  have eBody := gsa14CIfN hg hK hκ (ginT_succ hK hP0) (ginT_succ hK hP1)
    (ginT_isZero hK hLv) (decide (i = 0))
    (gsa14CSucc hg hK hκ hP0 eP0) (gsa14CSucc hg hK hκ hP1 eP1) (gsa14CIsZ hg hK hκ hLv eLv)
  exact (gsa14NSubLamApp hg (gskT_H hd) hρ hbody hu).trans eBody

/-- Full append primitive computation, including its literal numeric fuel. -/
theorem gsa14AppCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (el : GinE (gsa14SN g d s l) (giNum g L) (TmS g (giNatTy g)))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskAppI d l a)) (giNum g (gskAppc gskNice L A)) (TmS g (giNatTy g)) := by
  have hK := gskT_K hd
  have hUp := gskT_Up hd ha
  have hLv := gskT_Lv hd
  have hRv := gskT_Rv hd
  have hbody := gskT_ifN hK (ginT_isZero hK hLv)
    (ginT_succ hK (gskT_pair hK hUp (ginT_zero hK)))
    (ginT_succ hK (gskT_pair hK (ginT_hd hK hLv) (gskT_apN hK hRv (ginT_tl hK hLv))))
  have hstep := ginT_lam (gskT_H hd) (ginT_nat (gskT_H hd)) (ginT_nat hK) hbody
  have hbase := gskT_baseN hd
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd hbase hstep (ginT_succ hd hl)
  have hLL := gsa14NLLT hg hd hs
  have hz' := gsa14NSubT hg hd hs hbase
  have hs' := gsa14NSubT (gskT_H hg) (gskT_H hd) hLL hstep
  have efuel := gsa14CSucc hg hd hs hl el
  have e1 := (gsa14NRecSub hg hd hs hbase hstep (ginT_succ hd hl)).trans
    ((gslCongRec gskNN gskT_NN gskNNSub hg (.refl hz') (.refl hs') efuel
      (gslT_subN hg hd hs (ginT_succ hd hl))).trans
      (gsa14NIterSub hg hd hs hbase hstep (L + 1)).symm)
  have hrun : gsa14NRun g (gsa14NSub g d s
      (gsa14NIter d (gskBaseN d) (gskAppStep d a) (L + 1))) (gskAppG gskNice A (L + 1)) :=
    gsa14NIterCompute hd hbase hstep (fun k => gskAppG gskNice A k)
    (fun h σ => GinE (gsa14SN h d σ a) (giNum h A) (TmS h (giNatTy h)))
    (fun hG hS _ => gsa14NBaseCompute hG hd hS)
    (fun k hG hS eA hF hR => gsa14AppStepCompute hd ha hG hS eA k hF hR) (L + 1) hg hs ea
  have hls := gslT_subN hg hd hs hl
  exact (gsa14NAplSub hg hd hs hrec hl).trans
    ((gsa14NAplCong hg e1 (.refl hls) hls).trans (hrun hls el))

end
end Gat
end TreeCalculus
