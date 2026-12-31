/-
# Natural motive for the internal fixed-budget binary action

The premise combines the numeric syntax recognizer with the literal binary
operation view. Every child action uses the same fuel as the outer action.

* **`gsa14WordBinActSub`**: actual substitution of the child composition.
* **`gsa14WordBinaryF_fam`**, **`gsa14WordBinaryAll_fam`**: actual natural
  motives for the universal binary-action eliminator.

Not proved here. The universal eliminator proof, uniform numeric fragment
soundness, or arbitrary-code inversion.
-/
import TreeCalculus.GatSelfAcceptWordUnitFam
import TreeCalculus.GatSelfAcceptWordBinary

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14WordBinAct (g n t z : Tm) : Tm :=
  gsa14WordMulAct g (gsa14WordFun g n) (gsa14FragLeft (gskAlgT g) t) (gsa14FragRight (gskAlgT g) t) z

def gsa14WordBinaryGuard (g n t : Tm) : Tm :=
  gskAnd (gskAlgT g) (gsa14MonTOKI g n t) (gsa14FragBinary (gskAlgT g) t)

section
variable {g d s n t z n' t' z' : Tm}

theorem gsa14WordBinAct_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordBinAct g n t z) (TmS g (giNatTy g)) :=
  gsa14WordMulAct_typed hg (gsa14WordFun_typed hg hn)
    (gsa14FragLeft_typed hg ht) (gsa14FragRight_typed hg ht) hz

theorem gsa14WordBinActSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d))) (hz : GinT z (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g)))
    (ez : GinE (gsa14SN g d s z) z' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14WordBinAct d n t z)) (gsa14WordBinAct g n' t' z') (TmS g (giNatTy g)) :=
  gsa14WordMulActSub hg hd hs (gsa14WordFun_typed hd hn)
    (gsa14FragLeft_typed hd ht) (gsa14FragRight_typed hd ht) hz (gsa14WordFunSub hg hd hs hn en)
    (gsa14FragLeftSub hg hd hs ht et) (gsa14FragRightSub hg hd hs ht et) ez

theorem gsa14WordBinActCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) (et : GinE t t' (TmS g (giNatTy g)))
    (ez : GinE z z' (TmS g (giNatTy g))) :
    GinE (gsa14WordBinAct g n t z) (gsa14WordBinAct g n' t' z') (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gsa14WordBinAct_typed hg hn ht hz)).symm.trans
    (gsa14WordBinActSub hg hg (gsa14IdSub_typed hg) hn ht hz
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) ht).trans et)
      ((gsa14TmId hg (ginT_nat hg) hz).trans ez))

theorem gsa14WordBinaryGuard_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) : GinT (gsa14WordBinaryGuard g n t) (TmS g (ginBo g)) :=
  gskT_ifB hg (gsa14MonTOK_typed hg hn ht) (gsa14FragBinary_typed hg ht) (ginT_false hg)

theorem gsa14WordBinaryGuardSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (ht : GinT t (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14WordBinaryGuard d n t)) (gsa14WordBinaryGuard g n' t') (TmS g (ginBo g)) :=
  (gsa14And_sub hg hd hs (gsa14MonTOK_typed hd hn ht) (gsa14FragBinary_typed hd ht)).trans
    (gslCongIf hg (gsa14FragBinarySub hg hd hs ht et) (.refl (ginT_false hg))
      (gsa14MonTOKSub hg hd hs hn ht en et) (gslT_subB hg hd hs (gsa14MonTOK_typed hd hn ht)))

theorem gsa14WordBinaryGuardCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (en : GinE n n' (TmS g (giNatTy g)))
    (et : GinE t t' (TmS g (giNatTy g))) :
    GinE (gsa14WordBinaryGuard g n t) (gsa14WordBinaryGuard g n' t') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gsa14WordBinaryGuard_typed hg hn ht)).symm.trans
    (gsa14WordBinaryGuardSub hg hg (gsa14IdSub_typed hg) hn ht
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) ht).trans et))

end

def gsa14WordBinaryF (g n t z : Tm) : Tm :=
  gsa14NatImpF g (gsa14WordBinaryGuard g n t) (gsa14WordDecI g n t z) (gsa14WordBinAct g n t z)

theorem gsa14WordBinaryF_fam : GsiFam3 gsa14WordBinaryF where
  ty := fun hg hn ht hz => gsa14NatImpF_typed hg (gsa14WordBinaryGuard_typed hg hn ht)
    (gsa14WordDec_typed hg hn ht hz) (gsa14WordBinAct_typed hg hn ht hz)
  sub := fun hg hd hs hn ht hz =>
    (gsa14NatImpF_sub hg hd hs (gsa14WordBinaryGuard_typed hd hn ht)
      (gsa14WordDec_typed hd hn ht hz) (gsa14WordBinAct_typed hd hn ht hz)).trans
      (gsa14NatImpF_cong hg
        (gsa14WordBinaryGuardSub hg hd hs hn ht (.refl (gslT_subN hg hd hs hn)) (.refl (gslT_subN hg hd hs ht)))
        (gsa14WordDecSub hg hd hs hn ht hz (.refl (gslT_subN hg hd hs hn))
          (.refl (gslT_subN hg hd hs ht)) (.refl (gslT_subN hg hd hs hz)))
        (gsa14WordBinActSub hg hd hs hn ht hz (.refl (gslT_subN hg hd hs hn))
          (.refl (gslT_subN hg hd hs ht)) (.refl (gslT_subN hg hd hs hz))))
  cong := fun hg hn ht hz en et ez => gsa14NatImpF_cong hg (gsa14WordBinaryGuardCong hg hn ht en et)
    (gsa14WordDecCong hg hn ht hz en et ez) (gsa14WordBinActCong hg hn ht hz en et ez)

def gsa14WordBinaryAll (g n : Tm) : Tm := gsePi (gsiPi3 gsa14WordBinaryF) g n
theorem gsa14WordBinaryAll_fam : GseFam gsa14WordBinaryAll := gsePi_fam (gsiPi3_fam gsa14WordBinaryF_fam)

end Gat
end TreeCalculus
