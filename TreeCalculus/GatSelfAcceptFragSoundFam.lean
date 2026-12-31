/-
# Actual universal motive for soundness of original numeric certificates

The motive quantifies inside the object theory over a fixed global syntax
budget, an arbitrary original coded problem, and every numeric suffix.
Its only premise is the literal restricted syntax recognizer's truth.

* **`gsa14FragLeafF_fam`**, **`gsa14FragSoundAll_fam`**: actual natural
  identity-valued motives for certificate-fuel induction.
* **`gsa14FragSoundIH`**: apply the actual universal internal IH at the
  recursive original problem, global budget and suffix requested.

Not proved here. The certificate induction step, the resulting uniform
soundness term, or arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptWordAll
import TreeCalculus.GatSelfAcceptFragFields
import TreeCalculus.GatSelfAcceptFragSucc

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m x z n' m' x' : Tm}

theorem gsa14FragValidCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) (em : GinE m m' (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) :
    GinE (gsa14FragValidI g n m x) (gsa14FragValidI g n' m' x') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gsa14FragValid_typed hg hn hm hx)).symm.trans
    (gsa14FragValidSub hg hg (gsa14IdSub_typed hg) hn hm hx
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) hm).trans em)
      ((gsa14TmId hg (ginT_nat hg) hx).trans ex))

theorem gsa14FragEqLeftCong (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) :
    GinE (gsa14FragEqLeft (gskAlgT g) x) (gsa14FragEqLeft (gskAlgT g) x') (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gsa14FragEqLeft_typed hg hx)).symm.trans
    (gsa14FragEqLeftSub hg hg (gsa14IdSub_typed hg) hx ((gsa14TmId hg (ginT_nat hg) hx).trans ex))

theorem gsa14FragEqRightCong (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) :
    GinE (gsa14FragEqRight (gskAlgT g) x) (gsa14FragEqRight (gskAlgT g) x') (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gsa14FragEqRight_typed hg hx)).symm.trans
    (gsa14FragEqRightSub hg hg (gsa14IdSub_typed hg) hx ((gsa14TmId hg (ginT_nat hg) hx).trans ex))

end

def gsa14FragLeafF (g n m x z : Tm) : Tm :=
  gsa14NatImpF g (gsa14FragValidI g n m x)
    (gsa14WordDecI g m (gsa14FragEqLeft (gskAlgT g) x) z)
    (gsa14WordDecI g m (gsa14FragEqRight (gskAlgT g) x) z)

theorem gsa14FragLeafF_fam : gsa14Fam4 gsa14FragLeafF where
  ty := fun hg hn hm hx hz => gsa14NatImpF_typed hg (gsa14FragValid_typed hg hn hm hx)
    (gsa14WordDec_typed hg hm (gsa14FragEqLeft_typed hg hx) hz)
    (gsa14WordDec_typed hg hm (gsa14FragEqRight_typed hg hx) hz)
  sub := fun hg hd hs hn hm hx hz =>
    (gsa14NatImpF_sub hg hd hs (gsa14FragValid_typed hd hn hm hx)
      (gsa14WordDec_typed hd hm (gsa14FragEqLeft_typed hd hx) hz)
      (gsa14WordDec_typed hd hm (gsa14FragEqRight_typed hd hx) hz)).trans
      (gsa14NatImpF_cong hg
        (gsa14FragValidSub hg hd hs hn hm hx (.refl (gslT_subN hg hd hs hn))
          (.refl (gslT_subN hg hd hs hm)) (.refl (gslT_subN hg hd hs hx)))
        (gsa14WordDecSub hg hd hs hm (gsa14FragEqLeft_typed hd hx) hz (.refl (gslT_subN hg hd hs hm))
          (gsa14FragEqLeftSub hg hd hs hx (.refl (gslT_subN hg hd hs hx))) (.refl (gslT_subN hg hd hs hz)))
        (gsa14WordDecSub hg hd hs hm (gsa14FragEqRight_typed hd hx) hz (.refl (gslT_subN hg hd hs hm))
          (gsa14FragEqRightSub hg hd hs hx (.refl (gslT_subN hg hd hs hx))) (.refl (gslT_subN hg hd hs hz))))
  cong := fun hg hn hm hx hz en em ex ez => gsa14NatImpF_cong hg
    (gsa14FragValidCong hg hn hm hx en em ex)
    (gsa14WordDecCong hg hm (gsa14FragEqLeft_typed hg hx) hz em (gsa14FragEqLeftCong hg hx ex) ez)
    (gsa14WordDecCong hg hm (gsa14FragEqRight_typed hg hx) hz em (gsa14FragEqRightCong hg hx ex) ez)

def gsa14FragSoundF (g n m x : Tm) : Tm := gsa14Pi4 gsa14FragLeafF g n m x
theorem gsa14FragSoundF_fam : GsiFam3 gsa14FragSoundF := gsa14Pi4_fam gsa14FragLeafF_fam

def gsa14FragSoundAll (g n : Tm) : Tm := gsePi (gsiPi3 gsa14FragSoundF) g n
theorem gsa14FragSoundAll_fam : GseFam gsa14FragSoundAll := gsePi_fam (gsiPi3_fam gsa14FragSoundF_fam)

section
variable {g n m x z h : Tm}

def gsa14FragSoundIH (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14FragSoundAll g n))) :
    gsa14NatImp g (gsa14FragValidI g n m x)
      (gsa14WordDecI g m (gsa14FragEqLeft (gskAlgT g) x) z)
      (gsa14WordDecI g m (gsa14FragEqRight (gskAlgT g) x) z) := by
  have h1 := gseApPi (gsiPi3_fam gsa14FragSoundF_fam) hg hn hh hm
  have h2 := gsiApPi3 gsa14FragSoundF_fam hg hn hm h1 hx
  have hE := ginT_NE hg
  have hS := ginT_sgN hg hz
  have hN := gseT_WN hg hn
  have hM := gseT_WN hg hm
  have hX := gseT_WN hg hx
  have hQ := ginT_qN hg
  have eF := (gsa14FragLeafF_fam.sub hg hE hS hN hM hX hQ).trans
    (gsa14FragLeafF_fam.cong hg (gslT_subN hg hE hS hN) (gslT_subN hg hE hS hM)
      (gslT_subN hg hE hS hX) (gslT_subN hg hE hS hQ)
      (gseS_wkSgN hg (ginT_nat hg) hn hz) (gseS_wkSgN hg (ginT_nat hg) hm hz)
      (gseS_wkSgN hg (ginT_nat hg) hx hz) (ginS_qN hg hz))
  let f := gsiApl3 gsa14FragSoundF g n m (gseApl (gsiPi3 gsa14FragSoundF) g n h m) x
  exact ⟨gsa14FragValid_typed hg hn hm hx,
    gsa14WordDec_typed hg hm (gsa14FragEqLeft_typed hg hx) hz,
    gsa14WordDec_typed hg hm (gsa14FragEqRight_typed hg hx) hz,
    Examples.TT.aplTm g (giNatTy g)
      (gsa14FragLeafF (giNE g) (gseWN g n) (gseWN g m) (gseWN g x) (qS g (giNatTy g))) f z,
    ginConv hg (ginT_apl hg (ginT_nat hg) (gsa14FragLeafF_fam.ty hE hN hM hX hQ) h2 hz) eF⟩

end
end Gat
end TreeCalculus
