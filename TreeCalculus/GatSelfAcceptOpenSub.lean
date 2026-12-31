/-
# Open substitution laws for coded substitution

The laws retain arbitrary open syntax codes and arbitrary open recursive
functions. No numeral evaluation or set-model equality is used.

* **`gsa14OpenSubLc`**, **`gsa14OpenSubT`**, **`gsa14OpenSubS`** assemble
  substitution through the actual code-recursion macros from primitive object
  substitution laws and their lifted lambda/recursor equations.

Not proved here. Whole checker naturality, the uniform internal monotonicity
term, or internal monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenOps

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a rr t l a' r' t' l' : Tm}

theorem gsa14OpenSubHd (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hr : GinT rr (TmS d (gskNN d)))
    (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g)))
    (er : GinE (gsa14NSub g d s rr) r' (TmS g (gskNN g))) :
    GinE (gsa14SN g d s (gskSubHdI d a rr t)) (gskSubHdI g a' r' t')
      (TmS g (giNatTy g)) := by
  have hhalf := gskT_half hd ht
  have ehalf := gsa14OHalf hg hd hs ht et
  have hleft := gskT_L hd hhalf
  have hright := gskT_R hd hhalf
  have eleft := gsa14OL hg hd hs hhalf ehalf
  have eright := gsa14OR hg hd hs hhalf ehalf
  have hcall := gskT_apN hd hr hright
  have ecall := (gsa14NAplSub hg hd hs hr hright).trans
    (gsa14NAplCong hg er eright (gslT_subN hg hd hs hright))
  have hpair := gskT_pair hd hleft hcall
  have epair := gsa14OPair hg hd hs hleft hcall eleft ecall
  have hdblp := ginT_dbl hd hpair
  have edblp := gsa14ODbl hg hd hs hpair epair
  have htrue := ginT_succ hd hdblp
  have etrue := gsa14OSucc hg hd hs hdblp edblp
  have hdrop := ginT_drop hd ha hhalf
  have edrop := gsa14ODrop hg hd hs ha hhalf ea ehalf
  have hz := ginT_isZero hd hdrop
  have ez := gsa14OIsZ hg hd hs hdrop edrop
  have hdblh := ginT_dbl hd hhalf
  have edblh := gsa14ODbl hg hd hs hhalf ehalf
  have hnth := ginT_nth hd ha hhalf
  have enth := gsa14ONth hg hd hs ha hhalf ea ehalf
  have hfalse := gskT_ifN hd hz hdblh hnth
  have efalse := gsa14OIfN hg hd hs hdblh hnth hz edblh enth ez
  exact gsa14OIfN hg hd hs htrue hfalse (ginT_odd hd ht) etrue efalse (gsa14OOdd hg hd hs ht et)

theorem gsa14OpenSubBody (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hr : GinT rr (TmS d (gskNN d)))
    (hl : GinT l (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (er : GinE (gsa14NSub g d s rr) r' (TmS g (gskNN g)))
    (el : GinE (gsa14SN g d s l) l' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubBody d a rr l)) (gskSubBody g a' r' l')
      (TmS g (giNatTy g)) := by
  have hhd := ginT_hd hd hl
  have htl := ginT_tl hd hl
  have eh := gsa14OpenSubHd hg hd hs ha hr hhd ea (gsa14OHd hg hd hs hl el) er
  have hrh := gskT_subHd hd ha hr hhd
  have hcall := gskT_apN hd hr htl
  have ec := (gsa14NAplSub hg hd hs hr htl).trans
    (gsa14NAplCong hg er (gsa14OTl hg hd hs hl el) (gslT_subN hg hd hs htl))
  have hp := gskT_pair hd hrh hcall
  have ep := gsa14OPair hg hd hs hrh hcall eh ec
  exact gsa14OIfN hg hd hs (ginT_zero hd) (ginT_succ hd hp) (ginT_isZero hd hl)
    (ginZeroSub hg hd hs) (gsa14OSucc hg hd hs hp ep) (gsa14OIsZ hg hd hs hl el)

/-- Congruence through the actual three weakenings into the code-recursion body. -/
theorem gsa14UpCong (hg : GinT g Con) (ea : GinE a a' (TmS g (giNatTy g))) :
    GinE (gskUp g a) (gskUp g a') (TmS (gskK g) (giNatTy (gskK g))) :=
  gseCongWkN (gskT_H hg) (ginT_nat (gskT_H hg))
    (gseCongWkN (ginT_NE hg) (gskT_NN (ginT_NE hg)) (gseCongWkN hg (ginT_nat hg) ea))

theorem gsa14OpenSubStep (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) (gskSubStep d a))
      (gskSubStep g a') (TmS (gskH g) (gskNN (gskH g))) := by
  have hK := gskT_K hd
  have hA := gskT_Up hd ha
  have hR := gskT_Rv hd
  have hL := gskT_Lv hd
  have hbody := gskT_subBody hK hA hR hL
  exact (gsa14NLamSub (gskT_H hg) (gskT_H hd) (gsa14NLLT hg hd hs) hbody).trans
    (gsa14NLamCong (gskT_H hg)
      (gsa14OpenSubBody (gskT_K hg) hK (gsa14NLLNT hg hd hs) hA hR hL
        ((gsa14OpenUp hg hd hs ha).trans (gsa14UpCong hg ea))
        (gsa14OpenRv hg hd hs) (gsa14OpenLv hg hd hs)))

/-- Open coded-list substitution, with arbitrary derivably equal target inputs. -/
theorem gsa14OpenSubLc (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (el : GinE (gsa14SN g d s l) l' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubLcI d a l)) (gskSubLcI g a' l') (TmS g (giNatTy g)) := by
  have hbody := gskT_subBody (gskT_K hd) (gskT_Up hd ha) (gskT_Rv hd) (gskT_Lv hd)
  have hstep := ginT_lam (gskT_H hd) (ginT_nat (gskT_H hd)) (ginT_nat (gskT_K hd)) hbody
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd (gskT_baseN hd) hstep (ginT_succ hd hl)
  have erec := (gsa14NRecSub hg hd hs (gskT_baseN hd) hstep (ginT_succ hd hl)).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (gsa14OpenBaseN hg hd hs)
      (gsa14OpenSubStep hg hd hs ha ea) (gsa14OSucc hg hd hs hl el)
      (gslT_subN hg hd hs (ginT_succ hd hl)))
  exact (gsa14NAplSub hg hd hs hrec hl).trans
    (gsa14NAplCong hg erec el (gslT_subN hg hd hs hl))

theorem gsa14OpenSubT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubTI d a t)) (gskSubTI g a' t') (TmS g (giNatTy g)) :=
  gsa14OHd hg hd hs (gskT_subLc hd ha (ginT_succ hd (gskT_pair hd ht (ginT_zero hd))))
    (gsa14OpenSubLc hg hd hs (ginT_succ hd (gskT_pair hd ht (ginT_zero hd))) ha ea
      (gsa14OSucc hg hd hs (gskT_pair hd ht (ginT_zero hd))
        (gsa14OPair hg hd hs ht (ginT_zero hd) et (ginZeroSub hg hd hs))))

theorem gsa14OpenSubS (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskSubSI d a t)) (gskSubSI g a' t') (TmS g (giNatTy g)) :=
  gsa14OPair hg hd hs (gskT_L hd ht) (gskT_subLc hd ha (gskT_R hd ht))
    (gsa14OL hg hd hs ht et)
    (gsa14OpenSubLc hg hd hs (gskT_R hd ht) ha ea (gsa14OR hg hd hs ht et))

end
end Gat
end TreeCalculus
