/-
# Literal substitution on numeric syntax codes computes internally

The whole substitution-on-code recursion is handled on arbitrary numeric
inputs, retaining malformed-code behavior. Its recursive function computation
is assembled from the actual primitive equations and the iterator theorem.

* **`gsa14SubLcCompute`**: derivable numeral values of a substitution code and
  list code produce the exact numeral `gskSubLc gskNice` by object equations.
* **`gsa14SubTCompute`**, **`gsa14SubSCompute`**: the actual term- and
  sort-substitution macros compute their specified numeric results.

Not proved here. The full checker computation schema, uniform internal fuel
monotonicity, or monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptApp

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a l t rr f : Tm} {A L T : Nat}

/-- Applying a predecessor with known numeric computation after substitution. -/
theorem gsa14CApN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hr : GinT rr (TmS d (gskNN d))) (ht : GinT t (TmS d (giNatTy d)))
    (F : Nat → Nat) (hF : gsa14NRun g f F)
    (er : GinE (gsa14NSub g d s rr) f (TmS g (gskNN g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskApN d rr t)) (giNum g (F T)) (TmS g (giNatTy g)) := by
  have hts := gslT_subN hg hd hs ht
  exact (gsa14NAplSub hg hd hs hr ht).trans
    ((gsa14NAplCong hg er (.refl hts) hts).trans (hF hts et))

/-- The actual coded-head substitution, including both malformed-code branches. -/
theorem gsa14SubHdCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hr : GinT rr (TmS d (gskNN d)))
    (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g)))
    (F : Nat → Nat) (hF : gsa14NRun g f F)
    (er : GinE (gsa14NSub g d s rr) f (TmS g (gskNN g))) :
    GinE (gsa14SN g d s (gskSubHdI d a rr t))
      (giNum g (gskSubHd gskNice A F T)) (TmS g (giNatTy g)) := by
  have hhalf := gskT_half hd ht
  have ehalf := gsa14CHalf hg hd hs ht et
  have hleft := gskT_L hd hhalf
  have hright := gskT_R hd hhalf
  have eleft := gsa14CL hg hd hs hhalf ehalf
  have eright := gsa14CR hg hd hs hhalf ehalf
  have hcall := gskT_apN hd hr hright
  have ecall := gsa14CApN hg hd hs hr hright F hF er eright
  have hpair := gskT_pair hd hleft hcall
  have epair := gsa14CPair hg hd hs hleft hcall eleft ecall
  have hdblp := ginT_dbl hd hpair
  have edblp := gsa14CDbl hg hd hs hpair epair
  have htrue := ginT_succ hd hdblp
  have etrue := gsa14CSucc hg hd hs hdblp edblp
  have hdrop := ginT_drop hd ha hhalf
  have edrop := gsa14CDrop hg hd hs ha hhalf ea ehalf
  have hz := ginT_isZero hd hdrop
  have ez := gsa14CIsZ hg hd hs hdrop edrop
  have hdblh := ginT_dbl hd hhalf
  have edblh := gsa14CDbl hg hd hs hhalf ehalf
  have hnth := ginT_nth hd ha hhalf
  have enth := gsa14CNth hg hd hs ha hhalf ea ehalf
  have hfalse := gskT_ifN hd hz hdblh hnth
  have efalse := gsa14CIfN hg hd hs hdblh hnth hz (decide (ginDrop A (T / 2) = 0)) edblh enth ez
  exact gsa14CIfN hg hd hs htrue hfalse (ginT_odd hd ht) (decide (T % 2 = 1))
    etrue efalse (gsa14COdd hg hd hs ht et)

/-- One actual substitution step computes from its predecessor's computation. -/
theorem gsa14SubStepCompute (hd : GinT d Con) (ha : GinT a (TmS d (giNatTy d)))
    (hg : GinT g Con) (hs : GinT s (Sub g d))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g)))
    (k : Nat) (hf : GinT f (TmS g (gskNN g)))
    (hr : gsa14NRun g f (gskSubLG gskNice A k)) :
    gsa14NRun g (gsa14NSub g (gskH d) (gsa14NAtStep g d s (giNum g k) f) (gskSubStep d a))
      (gskSubLG gskNice A (k + 1)) := by
  intro u i hu eu
  have hK := gskT_K hd
  have hUp := gskT_Up hd ha
  have hRv := gskT_Rv hd
  have hLv := gskT_Lv hd
  have hHd := ginT_hd hK hLv
  have hTl := ginT_tl hK hLv
  have hHead := gskT_subHd hK hUp hRv hHd
  have hRec := gskT_apN hK hRv hTl
  have hPair := gskT_pair hK hHead hRec
  have hbody := gskT_subBody hK hUp hRv hLv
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
  have eHead := gsa14SubHdCompute hg hK hκ hUp hRv hHd eUp eHd (gskSubLG gskNice A k) hr eRv
  have eRec := gsa14CApN hg hK hκ hRv hTl (gskSubLG gskNice A k) hr eRv eTl
  have ePair := gsa14CPair hg hK hκ hHead hRec eHead eRec
  have eBody := gsa14CIfN (i := 0) hg hK hκ (ginT_zero hK) (ginT_succ hK hPair)
    (ginT_isZero hK hLv) (decide (i = 0)) (ginZeroSub hg hK hκ)
    (gsa14CSucc hg hK hκ hPair ePair) (gsa14CIsZ hg hK hκ hLv eLv)
  exact (gsa14NSubLamApp hg (gskT_H hd) hρ hbody hu).trans eBody

/-- Literal list-substitution computation at every pair of numeric codes. -/
theorem gsa14SubLcCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (el : GinE (gsa14SN g d s l) (giNum g L) (TmS g (giNatTy g)))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubLcI d a l)) (giNum g (gskSubLc gskNice A L)) (TmS g (giNatTy g)) := by
  have hK := gskT_K hd
  have hbody := gskT_subBody hK (gskT_Up hd ha) (gskT_Rv hd) (gskT_Lv hd)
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
      (gsa14NIter d (gskBaseN d) (gskSubStep d a) (L + 1))) (gskSubLG gskNice A (L + 1)) :=
    gsa14NIterCompute hd hbase hstep (fun k => gskSubLG gskNice A k)
    (fun h σ => GinE (gsa14SN h d σ a) (giNum h A) (TmS h (giNatTy h)))
    (fun hG hS _ => gsa14NBaseCompute hG hd hS)
    (fun k hG hS eA hF hR => gsa14SubStepCompute hd ha hG hS eA k hF hR) (L + 1) hg hs ea
  have hls := gslT_subN hg hd hs hl
  exact (gsa14NAplSub hg hd hs hrec hl).trans
    ((gsa14NAplCong hg e1 (.refl hls) hls).trans (hrun hls el))

/-- Term-substitution computation, with its actual singleton-list fuel. -/
theorem gsa14SubTCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubTI d a t)) (giNum g (gskSubT gskNice A T)) (TmS g (giNatTy g)) :=
  gsa14CHd hg hd hs (gskT_subLc hd ha (ginT_succ hd (gskT_pair hd ht (ginT_zero hd))))
    (gsa14SubLcCompute hg hd hs (ginT_succ hd (gskT_pair hd ht (ginT_zero hd))) ha
      (gsa14CSucc hg hd hs (gskT_pair hd ht (ginT_zero hd))
        (gsa14CPair (j := 0) hg hd hs ht (ginT_zero hd) et (ginZeroSub hg hd hs))) ea)

/-- Sort-substitution computation, with its unchanged declaration tag. -/
theorem gsa14SubSCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) (giNum g A) (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) (giNum g T) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubSI d a t)) (giNum g (gskSubS gskNice A T)) (TmS g (giNatTy g)) :=
  gsa14CPair hg hd hs (gskT_L hd ht) (gskT_subLc hd ha (gskT_R hd ht))
    (gsa14CL hg hd hs ht et)
    (gsa14SubLcCompute hg hd hs (gskT_R hd ht) ha (gsa14CR hg hd hs ht et) ea)

end
end Gat
end TreeCalculus
