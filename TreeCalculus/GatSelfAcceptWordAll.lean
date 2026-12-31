/-
# Actual universal suffix equality for the fixed-budget numeric decoder

The family quantifies over an arbitrary natural suffix inside the object
theory. Its naturality uses only the actual decoder substitution equations.
No interpretation or equality of externally flattened words is used.

* **`gsa14WordEq_fam`**: the actual natural three-index family of decoder
  action equalities, universally quantified over suffixes.
* **`gsa14WordEqAp`**: apply an actual proof of that family to an arbitrary
  open suffix and retain its explicit internal identity proof term.

Not proved here. Uniform numeric fragment certificate soundness or
arbitrary numeric grammar inversion.
-/
import TreeCalculus.GatSelfAcceptWordUnitFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Naturality in four numeric indices, expressed by actual source equations. -/
structure gsa14Fam4 (F : Tm → Tm → Tm → Tm → Tm → Tm) : Prop where
  ty : ∀ {g a b c e}, GinT g Con → GinT a (TmS g (giNatTy g)) → GinT b (TmS g (giNatTy g)) →
    GinT c (TmS g (giNatTy g)) → GinT e (TmS g (giNatTy g)) → GinT (F g a b c e) (Ty g)
  sub : ∀ {g d s a b c e}, GinT g Con → GinT d Con → GinT s (Sub g d) →
    GinT a (TmS d (giNatTy d)) → GinT b (TmS d (giNatTy d)) → GinT c (TmS d (giNatTy d)) →
    GinT e (TmS d (giNatTy d)) →
    GinE (tySub g d (F d a b c e) s)
      (F g (gsa14SN g d s a) (gsa14SN g d s b) (gsa14SN g d s c) (gsa14SN g d s e)) (Ty g)
  cong : ∀ {g a b c e a' b' c' e'}, GinT g Con → GinT a (TmS g (giNatTy g)) →
    GinT b (TmS g (giNatTy g)) → GinT c (TmS g (giNatTy g)) → GinT e (TmS g (giNatTy g)) →
    GinE a a' (TmS g (giNatTy g)) → GinE b b' (TmS g (giNatTy g)) →
    GinE c c' (TmS g (giNatTy g)) → GinE e e' (TmS g (giNatTy g)) →
    GinE (F g a b c e) (F g a' b' c' e') (Ty g)

def gsa14Pi4 (F : Tm → Tm → Tm → Tm → Tm → Tm) (g a b c : Tm) : Tm :=
  Examples.TT.piTy g (giNatTy g)
    (F (giNE g) (gseWN g a) (gseWN g b) (gseWN g c) (qS g (giNatTy g)))

theorem gsa14Pi4_fam {F : Tm → Tm → Tm → Tm → Tm → Tm} (hF : gsa14Fam4 F) :
    GsiFam3 (gsa14Pi4 F) where
  ty := fun hg ha hb hc => ginT_pi hg (ginT_nat hg)
    (hF.ty (ginT_NE hg) (gseT_WN hg ha) (gseT_WN hg hb) (gseT_WN hg hc) (ginT_qN hg))
  sub := fun hg hd hs ha hb hc => by
    have hgN := ginT_NE hg
    have hdN := ginT_NE hd
    have hl := gslT_LN hg hd hs
    have hA := gseT_WN hd ha
    have hB := gseT_WN hd hb
    have hC := gseT_WN hd hc
    have hQ := ginT_qN hd
    exact (gseS_piNSub hg hd hs (hF.ty hdN hA hB hC hQ)).trans
      (gseCongPi hg (ginT_nat hg)
        ((hF.sub hgN hdN hl hA hB hC hQ).trans
          (hF.cong hgN (gslT_subN hgN hdN hl hA) (gslT_subN hgN hdN hl hB)
            (gslT_subN hgN hdN hl hC) (gslT_subN hgN hdN hl hQ)
            (gseS_wkLiftN hg hd hs ha) (gseS_wkLiftN hg hd hs hb)
            (gseS_wkLiftN hg hd hs hc) (gslS_qLift hg hd hs))))
  cong := fun hg ha hb hc ea eb ec => gseCongPi hg (ginT_nat hg)
    (hF.cong (ginT_NE hg) (gseT_WN hg ha) (gseT_WN hg hb) (gseT_WN hg hc) (ginT_qN hg)
      (gseCongWN hg ea) (gseCongWN hg eb) (gseCongWN hg ec) (.refl (ginT_qN hg)))

def gsa14WordEqF (g m a b z : Tm) : Tm :=
  gseIdN g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z)

theorem gsa14WordEqF_fam : gsa14Fam4 gsa14WordEqF where
  ty := fun hg hm ha hb hz => ginT_id hg (ginT_nat hg)
    (gsa14WordDec_typed hg hm ha hz) (gsa14WordDec_typed hg hm hb hz)
  sub := fun hg hd hs hm ha hb hz =>
    (ginS_idSubN hg hd hs (gsa14WordDec_typed hd hm ha hz) (gsa14WordDec_typed hd hm hb hz)).trans
      (ginCongId hg (ginT_nat hg)
        (gsa14WordDecSub hg hd hs hm ha hz (.refl (gslT_subN hg hd hs hm))
          (.refl (gslT_subN hg hd hs ha)) (.refl (gslT_subN hg hd hs hz)))
        (gsa14WordDecSub hg hd hs hm hb hz (.refl (gslT_subN hg hd hs hm))
          (.refl (gslT_subN hg hd hs hb)) (.refl (gslT_subN hg hd hs hz))))
  cong := fun hg hm ha hb hz em ea eb ez => ginCongId hg (ginT_nat hg)
    (gsa14WordDecCong hg hm ha hz em ea ez) (gsa14WordDecCong hg hm hb hz em eb ez)

def gsa14WordEq (g m a b : Tm) : Tm := gsa14Pi4 gsa14WordEqF g m a b

theorem gsa14WordEq_fam : GsiFam3 gsa14WordEq := gsa14Pi4_fam gsa14WordEqF_fam

section
variable {g m a b z f : Tm}

def gsa14WordEqApl (g m a b f z : Tm) : Tm :=
  Examples.TT.aplTm g (giNatTy g)
    (gsa14WordEqF (giNE g) (gseWN g m) (gseWN g a) (gseWN g b) (qS g (giNatTy g))) f z

def gsa14WordEqAp (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hf : GinT f (TmS g (gsa14WordEq g m a b))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hE := ginT_NE hg
  have hS := ginT_sgN hg hz
  have hM := gseT_WN hg hm
  have hA := gseT_WN hg ha
  have hB := gseT_WN hg hb
  have hQ := ginT_qN hg
  have eF := (gsa14WordEqF_fam.sub hg hE hS hM hA hB hQ).trans
    (gsa14WordEqF_fam.cong hg (gslT_subN hg hE hS hM) (gslT_subN hg hE hS hA)
      (gslT_subN hg hE hS hB) (gslT_subN hg hE hS hQ)
      (gseS_wkSgN hg (ginT_nat hg) hm hz) (gseS_wkSgN hg (ginT_nat hg) ha hz)
      (gseS_wkSgN hg (ginT_nat hg) hb hz) (ginS_qN hg hz))
  exact ⟨gsa14WordDec_typed hg hm ha hz, gsa14WordDec_typed hg hm hb hz, gsa14WordEqApl g m a b f z,
    ginConv hg (ginT_apl hg (ginT_nat hg) (gsa14WordEqF_fam.ty hE hM hA hB hQ) hf hz) eF⟩

def gsa14WordEqIntro (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (body : gsa14NatEq (giNE g)
      (gsa14WordDecI (giNE g) (gseWN g m) (gseWN g a) (qS g (giNatTy g)))
      (gsa14WordDecI (giNE g) (gseWN g m) (gseWN g b) (qS g (giNatTy g)))) :
    {t : Tm // GinT t (TmS g (gsa14WordEq g m a b))} :=
  ⟨Examples.TT.lamTm g (giNatTy g)
      (gsa14WordEqF (giNE g) (gseWN g m) (gseWN g a) (gseWN g b) (qS g (giNatTy g))) body.term,
    ginT_lam hg (ginT_nat hg)
      (gsa14WordEqF_fam.ty (ginT_NE hg) (gseT_WN hg hm) (gseT_WN hg ha) (gseT_WN hg hb) (ginT_qN hg)) body.typed⟩

end
end Gat
end TreeCalculus
