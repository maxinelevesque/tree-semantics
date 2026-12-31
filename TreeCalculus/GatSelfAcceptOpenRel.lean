/-
# Whole checker dispatch preserves derivable open substitution

The relation interprets both algebras by the actual internal term algebra.
Its natural and Boolean components are typing plus derivable substitution
equations, with arbitrary open target values.

* **`gsa14RelOpen`** supplies every primitive field of the actual `GskRel`.
* **`gsa14StepSub`** assembles all twenty-one branches using `gskStepA_rel`.

Not proved here. The complete open checker recursor substitution equation,
the uniform internal monotonicity term, or internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a l a' l' : Tm}

/-- The open append step also respects arbitrary derivably equal parameters. -/
theorem gsa14OAppStep (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14NSub (gskH g) (gskH d) (gsa14NLL g d s) (gskAppStep d a))
      (gskAppStep g a') (TmS (gskH g) (gskNN (gskH g))) := by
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
        ((gsa14OpenUp hg hd hs ha).trans (gsa14UpCong hg ea))
        (gsa14OpenRv hg hd hs) (gsa14OpenLv hg hd hs)))

theorem gsa14OApp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hl : GinT l (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (el : GinE (gsa14SN g d s l) l' (TmS g (giNatTy g)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskAppI d l a)) (gskAppI g l' a') (TmS g (giNatTy g)) := by
  have hK := gskT_K hd
  have hA := gskT_Up hd ha
  have hF := gskT_Rv hd
  have hL := gskT_Lv hd
  have hbody := gskT_ifN hK (ginT_isZero hK hL)
    (ginT_succ hK (gskT_pair hK hA (ginT_zero hK)))
    (ginT_succ hK (gskT_pair hK (ginT_hd hK hL) (gskT_apN hK hF (ginT_tl hK hL))))
  have hstep := ginT_lam (gskT_H hd) (ginT_nat (gskT_H hd)) (ginT_nat hK) hbody
  have hrec := ginT_recC gskNN gskT_NN gskNNSub hd (gskT_baseN hd) hstep (ginT_succ hd hl)
  have erec := (gsa14NRecSub hg hd hs (gskT_baseN hd) hstep (ginT_succ hd hl)).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (gsa14OpenBaseN hg hd hs)
      (gsa14OAppStep hg hd hs ha ea) (gsa14OSucc hg hd hs hl el)
      (gslT_subN hg hd hs (ginT_succ hd hl)))
  exact (gsa14NAplSub hg hd hs hrec hl).trans
    (gsa14NAplCong hg erec el (gslT_subN hg hd hs hl))

end

def gsa14OpenRN (g d s a : Tm) (f : Unit → Tm) : Prop :=
  GinT a (TmS d (giNatTy d)) ∧ GinE (gsa14SN g d s a) (f ()) (TmS g (giNatTy g))
def gsa14OpenRB (g d s b : Tm) (f : Unit → Tm) : Prop :=
  GinT b (TmS d (ginBo d)) ∧ GinE (gsa14SB g d s b) (f ()) (TmS g (ginBo g))

/-- Primitive object equations, including the complete open recursive macros. -/
def gsa14RelOpen {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GskRel (gskAlgT d) (gskAlgT g) Unit where
  RN := gsa14OpenRN g d s
  RB := gsa14OpenRB g d s
  eq ha hb := ⟨ginT_eq hd ha.1 hb.1, gsa14OEq hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  isZ ha := ⟨ginT_isZero hd ha.1, gsa14OIsZ hg hd hs ha.1 ha.2⟩
  l ha := ⟨gskT_L hd ha.1, gsa14OL hg hd hs ha.1 ha.2⟩
  r ha := ⟨gskT_R hd ha.1, gsa14OR hg hd hs ha.1 ha.2⟩
  pair ha hb := ⟨gskT_pair hd ha.1 hb.1, gsa14OPair hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  hd ha := ⟨ginT_hd hd ha.1, gsa14OHd hg hd hs ha.1 ha.2⟩
  tl ha := ⟨ginT_tl hd ha.1, gsa14OTl hg hd hs ha.1 ha.2⟩
  drop ha hb := ⟨ginT_drop hd ha.1 hb.1, gsa14ODrop hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  nth ha hb := ⟨ginT_nth hd ha.1 hb.1, gsa14ONth hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  odd ha := ⟨ginT_odd hd ha.1, gsa14OOdd hg hd hs ha.1 ha.2⟩
  half ha := ⟨gskT_half hd ha.1, gsa14OHalf hg hd hs ha.1 ha.2⟩
  num k := ⟨ginT_num hd k, ginNumSub hg hd hs k⟩
  subS ha hb := ⟨gskT_subS hd ha.1 hb.1, gsa14OpenSubS hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  subT ha hb := ⟨gskT_subT hd ha.1 hb.1, gsa14OpenSubT hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  app ha hb := ⟨gskT_app hd ha.1 hb.1, gsa14OApp hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  ite ha hb hc := ⟨gskT_ifB hd ha.1 hb.1 hc.1,
    (gslS_ifSub hg hd hs hb.1 hc.1 ha.1).trans
      (gslCongIf hg hb.2 hc.2 ha.2 (gslT_subB hg hd hs ha.1))⟩
  ff := ⟨ginT_false hd, gslS_falseSub hg hd hs⟩

/-- All dispatch branches preserve actual open substitution equations. -/
theorem gsa14StepSub {g d s p p' x x' : Tm} {r r' : Tm → Tm}
    (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (giNatTy d))) (hx : GinT x (TmS d (giNatTy d)))
    (ep : GinE (gsa14SN g d s p) p' (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g)))
    (hr : ∀ {a a' : Tm}, GinT a (TmS d (giNatTy d)) →
      GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)) →
      GinT (r a) (TmS d (ginBo d)) ∧ GinE (gsa14SB g d s (r a)) (r' a') (TmS g (ginBo g))) :
    GinE (gsa14SB g d s (gskStepA (gskAlgT d) p r x))
      (gskStepA (gskAlgT g) p' r' x') (TmS g (ginBo g)) :=
  (gskStepA_rel (gsa14RelOpen hg hd hs) (p := p) (x := x) (r := r)
    (fp := fun _ => p') (fx := fun _ => x') (fr := fun _ => r')
    ⟨hp, ep⟩ (fun h => hr h.1 h.2) ⟨hx, ex⟩).2

end Gat
end TreeCalculus
