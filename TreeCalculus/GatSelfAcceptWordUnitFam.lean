/-
# Natural motive for the actual unit-action identity at every fuel

The only premise is the syntactic original-code unit view. The motive
quantifies over arbitrary numeric original codes and suffixes.

* **`gsa14WordUnitF_fam`**, **`gsa14WordUnitAll_fam`**: the actual natural
  families for the unit-action natural-number eliminator.

Not proved here. The unit-action eliminator proof, numeric fragment
certificate soundness, or arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragViews
import TreeCalculus.GatSelfAcceptWordProof
import TreeCalculus.GatSelfAcceptWordView

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n t z n' t' z' : Tm}

theorem gsa14WordDecCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) (et : GinE t t' (TmS g (giNatTy g)))
    (ez : GinE z z' (TmS g (giNatTy g))) :
    GinE (gsa14WordDecI g n t z) (gsa14WordDecI g n' t' z') (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gsa14WordDec_typed hg hn ht hz)).symm.trans
    (gsa14WordDecSub hg hg (gsa14IdSub_typed hg) hn ht hz
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) ht).trans et)
      ((gsa14TmId hg (ginT_nat hg) hz).trans ez))

theorem gsa14FragUnitCong (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g)))
    (et : GinE t t' (TmS g (giNatTy g))) :
    GinE (gsa14FragUnit (gskAlgT g) t) (gsa14FragUnit (gskAlgT g) t') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gsa14FragUnit_typed hg ht)).symm.trans
    (gsa14FragUnitSub hg hg (gsa14IdSub_typed hg) ht ((gsa14TmId hg (ginT_nat hg) ht).trans et))

end

def gsa14WordUnitF (g n t z : Tm) : Tm :=
  gsa14NatImpF g (gsa14FragUnit (gskAlgT g) t) (gsa14WordDecI g n t z) z

theorem gsa14WordUnitF_fam : GsiFam3 gsa14WordUnitF where
  ty := fun hg hn ht hz => gsa14NatImpF_typed hg (gsa14FragUnit_typed hg ht)
    (gsa14WordDec_typed hg hn ht hz) hz
  sub := fun hg hd hs hn ht hz =>
    (gsa14NatImpF_sub hg hd hs (gsa14FragUnit_typed hd ht) (gsa14WordDec_typed hd hn ht hz) hz).trans
      (gsa14NatImpF_cong hg (gsa14FragUnitSub hg hd hs ht (.refl (gslT_subN hg hd hs ht)))
        (gsa14WordDecSub hg hd hs hn ht hz (.refl (gslT_subN hg hd hs hn))
          (.refl (gslT_subN hg hd hs ht)) (.refl (gslT_subN hg hd hs hz))) (.refl (gslT_subN hg hd hs hz)))
  cong := fun hg hn ht hz en et ez => gsa14NatImpF_cong hg (gsa14FragUnitCong hg ht et)
    (gsa14WordDecCong hg hn ht hz en et ez) ez

def gsa14WordUnitAll (g n : Tm) : Tm := gsePi (gsiPi3 gsa14WordUnitF) g n
theorem gsa14WordUnitAll_fam : GseFam gsa14WordUnitAll := gsePi_fam (gsiPi3_fam gsa14WordUnitF_fam)

end Gat
end TreeCalculus
