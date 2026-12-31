/-
# Open substitution through the actual append recursion

The recursive function and every natural argument remain arbitrary object
terms. These equations are prerequisites for a natural family containing the
checker at an open fuel variable.

* **`gsa14OpenAppBody`** assembles substitution of the append body from
  primitive substitution and congruence equations.
* **`gsa14OpenAppStep`** passes substitution through the actual lambda step.
* **`gsa14OpenApp`**: the entire append macro commutes with an arbitrary
  typed CwF substitution at arbitrary open natural arguments.

Not proved here. The general internal monotonicity term or monoid-fragment
soundness.
-/
import TreeCalculus.GatSelfAcceptOpenBase

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a f l a' f' l' t t' : Tm}

/-- Congruence for the natural-valued lambda used by the code recursors. -/
theorem gsa14NLamCong (hg : GinT g Con)
    (et : GinE t t' (TmS (giNE g) (giNatTy (giNE g)))) :
    GinE (Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) t)
      (Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) t') (TmS g (gskNN g)) :=
  Derivable.opCong (f := 27) (Δ := Examples.TT.piCtx ++ [TmS Examples.TT.e01 (v 2)])
    (B := TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2)))
    (σ := [g, giNatTy g, giNatTy (giNE g), t])
    (τ := [g, giNatTy g, giNatTy (giNE g), t']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg))
      (.argsEqCons (.refl (ginT_nat (ginT_NE hg))) (.argsEqCons et (.argsEqNil .teleNil)))))

/-- The append body commutes with any substitution realizing its open arguments. -/
theorem gsa14OpenAppBody (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hf : GinT f (TmS d (gskNN d)))
    (hl : GinT l (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (ef : GinE (gsa14NSub g d s f) f' (TmS g (gskNN g)))
    (el : GinE (gsa14SN g d s l) l' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskAppBody d a f l)) (gskAppBody g a' f' l')
      (TmS g (giNatTy g)) := by
  have hA := gslT_subN hg hd hs ha
  have hL := gslT_subN hg hd hs hl
  have hHd := ginT_hd hd hl
  have hTl := ginT_tl hd hl
  have hR := gskT_apN hd hf hTl
  have eHd := (gsiHdSub hg hd hs hl).trans (gsiCongHd hg hL el)
  have eTl := (gsiTlSub hg hd hs hl).trans (gsiCongTl hg hL el)
  have eR := (gsa14NAplSub hg hd hs hf hTl).trans
    (gsa14NAplCong hg ef eTl (gslT_subN hg hd hs hTl))
  have e0 := (gsePairSub hg hd hs ha (ginT_zero hd)).trans
    (gseCongPair hg hA (gslT_subN hg hd hs (ginT_zero hd)) ea (ginZeroSub hg hd hs))
  have e1 := (gsePairSub hg hd hs hHd hR).trans
    (gseCongPair hg (gslT_subN hg hd hs hHd) (gslT_subN hg hd hs hR) eHd eR)
  have h0 := gskT_pair hd ha (ginT_zero hd)
  have h1 := gskT_pair hd hHd hR
  have ez := (gslS_isZeroSub hg hd hs hl).trans (gslCongIsZero hg hL el)
  exact (gseS_ifSubN hg hd hs (ginT_succ hd h0) (ginT_succ hd h1) (ginT_isZero hd hl)).trans
    (gseCongIfC giNatTy ginT_nat ginNatSub hg
      ((ginSuccSub hg hd h0 hs).trans (ginCongSucc hg e0))
      ((ginSuccSub hg hd h1 hs).trans (ginCongSucc hg e1)) ez
      (gslT_subB hg hd hs (ginT_isZero hd hl)))

/-- Substitution through the actual lifted append step, with an open parameter. -/
theorem gsa14OpenAppStep (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) :
    GinE (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) (gskAppStep d a))
      (gskAppStep g (gsa14SN g d s a)) (TmS (gskH g) (gskNN (gskH g))) := by
  have hK := gskT_K hd
  have hA := gskT_Up hd ha
  have hF := gskT_Rv hd
  have hL := gskT_Lv hd
  have hbody := gskT_ifN hK (ginT_isZero hK hL)
    (ginT_succ hK (gskT_pair hK hA (ginT_zero hK)))
    (ginT_succ hK (gskT_pair hK (ginT_hd hK hL) (gskT_apN hK hF (ginT_tl hK hL))))
  exact (gsa14NLamSub (gskT_H hg) (gskT_H hd) (gsa14NLLT hg hd hs) hbody).trans
    (gsa14NLamCong (gskT_H hg)
      (gsa14OpenAppBody (gskT_K hg) hK (gsa14NLLNT hg hd hs) hA hF hL
        (gsa14OpenUp hg hd hs ha) (gsa14OpenRv hg hd hs) (gsa14OpenLv hg hd hs)))

theorem gsa14OpenBaseN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14NSub g d s (gskBaseN d)) (gskBaseN g) (TmS g (gskNN g)) :=
  (gsa14NLamSub hg hd hs (ginT_zero (ginT_NE hd))).trans
    (gsa14NLamCong hg (ginZeroSub (ginT_NE hg) (ginT_NE hd) (gslT_LN hg hd hs)))

/-- The actual append recursor is natural on open inputs, not just numerals. -/
theorem gsa14OpenApp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d))) :
    GinE (gsa14SN g d s (gskAppI d l a))
      (gskAppI g (gsa14SN g d s l) (gsa14SN g d s a)) (TmS g (giNatTy g)) := by
  have hK := gskT_K hd
  have hA := gskT_Up hd ha
  have hF := gskT_Rv hd
  have hL := gskT_Lv hd
  have hbody := gskT_ifN hK (ginT_isZero hK hL)
    (ginT_succ hK (gskT_pair hK hA (ginT_zero hK)))
    (ginT_succ hK (gskT_pair hK (ginT_hd hK hL) (gskT_apN hK hF (ginT_tl hK hL))))
  have hstep := ginT_lam (gskT_H hd) (ginT_nat (gskT_H hd)) (ginT_nat hK) hbody
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd (gskT_baseN hd) hstep (ginT_succ hd hl)
  have hls := gslT_subN hg hd hs hl
  have en := ginSuccSub hg hd hl hs
  have erec := (gsa14NRecSub hg hd hs (gskT_baseN hd) hstep (ginT_succ hd hl)).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (gsa14OpenBaseN hg hd hs)
      (gsa14OpenAppStep hg hd hs ha) en (gslT_subN hg hd hs (ginT_succ hd hl)))
  exact (gsa14NAplSub hg hd hs hrec hl).trans
    (gsa14NAplCong hg erec (.refl hls) hls)

end
end Gat
end TreeCalculus
