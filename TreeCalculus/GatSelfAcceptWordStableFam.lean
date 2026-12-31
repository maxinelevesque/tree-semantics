/-
# The actual internal ordered-word stability induction motive

The motive quantifies over every packed syntax-code/suffix input. Syntax
recognition concerns the first projection only; the equality compares the
actual successive recursive decoding functions on the entire input.

* **`gsa14WordFunSub`**, **`gsa14WordApSub`**: arbitrary open substitution
  equations for the actual recursive decoding function and its application.
* **`gsa14WordStableCore_fam`**, **`gsa14WordStableAll_fam`**: natural
  identity-valued motives for actual internal natural-number induction.

Not proved here. The stability induction's base and step terms, or internal
soundness for accepted numeric fragment certificates.
-/
import TreeCalculus.GatSelfAcceptWordSucc
import TreeCalculus.GatSelfAcceptWordLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n u n' u' : Tm}

theorem gsa14WordFunSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g))) :
    GinE (gsa14NSub g d s (gsa14WordFun d n)) (gsa14WordFun g n') (TmS g (gskNN g)) :=
  (gsa14NRecSub hg hd hs (gsa14WordDecBase_typed hd) (gsa14WordDecStep_typed hd) hn).trans
    (gslCongRec gskNN gskT_NN gskNNSub hg (gsa14WordDecBaseSub hg hd hs)
      (gsa14WordDecStepSub hg hd hs) en (gslT_subN hg hd hs hn))

theorem gsa14WordApSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hu : GinT u (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (eu : GinE (gsa14SN g d s u) u' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskApN d (gsa14WordFun d n) u))
      (gskApN g (gsa14WordFun g n') u') (TmS g (giNatTy g)) :=
  (gsa14NAplSub hg hd hs (gsa14WordFun_typed hd hn) hu).trans
    (gsa14NAplCong hg (gsa14WordFunSub hg hd hs hn en) eu (gslT_subN hg hd hs hu))

theorem gsa14MonTOKCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hu : GinT u (TmS g (giNatTy g))) (en : GinE n n' (TmS g (giNatTy g)))
    (eu : GinE u u' (TmS g (giNatTy g))) :
    GinE (gsa14MonTOKI g n u) (gsa14MonTOKI g n' u') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gsa14MonTOK_typed hg hn hu)).symm.trans
    (gsa14MonTOKSub hg hg (gsa14IdSub_typed hg) hn hu
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) hu).trans eu))

theorem gsa14WordApCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hu : GinT u (TmS g (giNatTy g))) (en : GinE n n' (TmS g (giNatTy g)))
    (eu : GinE u u' (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordFun g n) u) (gskApN g (gsa14WordFun g n') u') (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gskT_apN hg (gsa14WordFun_typed hg hn) hu)).symm.trans
    (gsa14WordApSub hg hg (gsa14IdSub_typed hg) hn hu
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) hu).trans eu))

end

def gsa14WordStableCore (g n u : Tm) : Tm :=
  gsa14NatImpF g (gsa14MonTOKI g n (gskLI g u))
    (gskApN g (gsa14WordFun g (giSucc g n)) u) (gskApN g (gsa14WordFun g n) u)

theorem gsa14WordStableCore_fam : GseFam2 gsa14WordStableCore where
  ty := fun hg hn hu => gsa14NatImpF_typed hg (gsa14MonTOK_typed hg hn (gskT_L hg hu))
    (gskT_apN hg (gsa14WordFun_typed hg (ginT_succ hg hn)) hu)
    (gskT_apN hg (gsa14WordFun_typed hg hn) hu)
  sub := fun hg hd hs hn hu => by
    have hL := gskT_L hd hu
    have hA := gskT_apN hd (gsa14WordFun_typed hd (ginT_succ hd hn)) hu
    have hB := gskT_apN hd (gsa14WordFun_typed hd hn) hu
    have en := Derivable.refl (gslT_subN hg hd hs hn)
    have eu := Derivable.refl (gslT_subN hg hd hs hu)
    exact (gsa14NatImpF_sub hg hd hs (gsa14MonTOK_typed hd hn hL) hA hB).trans
      (gsa14NatImpF_cong hg (gsa14MonTOKSub hg hd hs hn hL en (gsa14OL hg hd hs hu eu))
        (gsa14WordApSub hg hd hs (ginT_succ hd hn) hu (ginSuccSub hg hd hn hs) eu)
        (gsa14WordApSub hg hd hs hn hu en eu))
  cong := fun hg hn hu en eu => gsa14NatImpF_cong hg
    (gsa14MonTOKCong hg hn (gskT_L hg hu) en (gseCongFst hg (gseCongUnpair hg hu eu)))
    (gsa14WordApCong hg (ginT_succ hg hn) hu (ginCongSucc hg en) eu)
    (gsa14WordApCong hg hn hu en eu)

def gsa14WordStableAll (g n : Tm) : Tm := gsePi gsa14WordStableCore g n

theorem gsa14WordStableAll_fam : GseFam gsa14WordStableAll := gsePi_fam gsa14WordStableCore_fam

end Gat
end TreeCalculus
