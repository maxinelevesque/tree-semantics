/-
# Original numeric substitution preserves the fixed operation interpretation

The substitution code is arbitrary INTERNAL numeric data, as are the
operation symbol and argument field. The original singleton-list recursion
is unfolded once; its recursive function and all argument computations are
retained. No list-image guard or host syntax recursion is used.

Not proved here. Finite presentation axiom lookup/classification, original
B11 as a whole, successor assembly, uniformFalse or literal typing export.
-/
import TreeCalculus.GatInternalPushDecode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gipSubFun (g s n : Tm) : Tm :=
  giRec g (gskNN (giNE g)) (gskBaseN g) (gskSubStep g s) n

theorem gipSubStep_typed {g s : Tm} (hg : GinT g Con) (hs : GinT s (TmS g (giNatTy g))) :
    GinT (gskSubStep g s) (TmS (gskH g) (gskNN (gskH g))) :=
  ginT_lam (gskT_H hg) (ginT_nat (gskT_H hg)) (ginT_nat (gskT_K hg))
    (gskT_subBody (gskT_K hg) (gskT_Up hg hs) (gskT_Rv hg) (gskT_Lv hg))

theorem gipSubFun_typed {g s n : Tm} (hg : GinT g Con)
    (hs : GinT s (TmS g (giNatTy g))) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gipSubFun g s n) (TmS g (gskNN g)) :=
  ginT_recC gskNN gskT_NN gskNNSub hg (gskT_baseN hg) (gipSubStep_typed hg hs) hn

/-- Open successor unfolding of the ORIGINAL substitution recursor and lambda. -/
theorem gipSubFunSuccAp {g s n l : Tm} (hg : GinT g Con)
    (hs : GinT s (TmS g (giNatTy g))) (hn : GinT n (TmS g (giNatTy g)))
    (hl : GinT l (TmS g (giNatTy g))) :
    GinE (gskApN g (gipSubFun g s (giSucc g n)) l)
      (gskSubBody g s (gipSubFun g s n) l) (TmS g (giNatTy g)) := by
  have hId := gsa14IdSub_typed hg
  have hH := gskT_H hg
  have hK := gskT_K hg
  have hF := gipSubFun_typed hg hs hn
  have hStep := gipSubStep_typed hg hs
  let τ := pair g (giNE g) (gskNN (giNE g)) (giSgN g n) (gipSubFun g s n)
  have hτ : GinT τ (Sub g (gskH g)) :=
    ginT_pair hg (ginT_NE hg) (gskT_NN (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hF (gskNNSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have hLL := gsa14NLLT hg hg hId
  have eSub := ginConvEq hg
    (gslCongTmSub hg hH (gskT_NN hH) hτ
      (gsa14OpenSubStep hg hg hId hs (gsa14TmId hg (ginT_nat hg) hs)))
    (gskNNSub hg hH hτ)
  have eAt := (gsa14NComp2 hg hH hH hτ hLL hStep).symm.trans eSub
  have e1 := (gsa14NRecSucc hg (gskT_baseN hg) hStep hn).trans eAt.symm
  have hAt := gsa14NAtStepT hg hg hId hn hF
  have hκ := gsa14NBodyAtT hg hg hId hn hF hl
  have hargs : Derivable giPres (.args [] [g, g, idS g, s, n, gipSubFun g s n, l]
      [g, g, idS g, s, n, gipSubFun g s n, l] gsa14NBodyCtx) :=
    .argsCons hg (.argsCons hg (.argsCons hId (.argsCons hs (.argsCons hn
      (.argsCons hF (.argsCons hl (.argsNil .teleNil)))))))
  have eS := (ginStepInst gsa14NUpAt_c _ hargs).trans (gsa14TmId hg (ginT_nat hg) hs)
  have eL := ginStepInst gsa14NLvAt_c _ hargs
  have eR := ginStepInst gsa14NRvAt_c _ hargs
  have eBody := gsa14OpenSubBody hg hK hκ (gskT_Up hg hs) (gskT_Rv hg) (gskT_Lv hg) eS eR eL
  exact (gsa14NAplCong hg e1 (.refl hl) hl).trans
    ((gsa14NSubLamApp hg hH hAt
      (gskT_subBody hK (gskT_Up hg hs) (gskT_Rv hg) (gskT_Lv hg)) hl).trans eBody)

def gipSubHdMap {g s r a b : Tm} (hg : GinT g Con)
    (hs : GinT s (TmS g (giNatTy g))) (hr : GinT r (TmS g (gskNN g))) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gskSubHdI g s r a) (gskSubHdI g s r b) := by
  have hE := ginT_NE hg
  have hp := ginT_p hg (ginT_nat hg)
  have hsW := gseT_WN hg hs
  have hrW := gsa14NSubT hE hg hp hr
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OpenSubHd hg hE (ginT_sgN hg hx) hsW hrW hq
      (gseS_wkSgN hg (ginT_nat hg) hs hx) (ginS_qN hg hx) (gsa14WordWeakCancel hg hr hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (gskT_subHd hE hsW hrW hq) w)
    (gskT_subHd hg hs hr w.left) (gskT_subHd hg hs hr w.right) (eAt w.left) (eAt w.right)

/-- The first substitution step preserves the interpreted head of every operation code. -/
def gipSubHdOpValue {g s r f a : Tm} (hg : GinT g Con)
    (hs : GinT s (TmS g (giNatTy g))) (hr : GinT r (TmS g (gskNN g)))
    (hf : GinT f (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g))) :
    gsa14NatEq g (gipValue g (gskSubHdI g s r (giSucc g (ginDblI g (gskPairI g f a)))))
      (gipSymbolValue g f) := by
  have hp := gskT_pair hg hf ha
  have ht := ginT_succ hg (ginT_dbl hg hp)
  have hh := gskT_half hg ht
  have hL := gskT_L hg hh
  have hR := gskT_apN hg hr (gskT_R hg hh)
  have hP := gskT_pair hg hL hR
  have hT := ginT_succ hg (ginT_dbl hg hP)
  have hF := gskT_ifN hg (ginT_isZero hg (ginT_drop hg hs hh))
    (ginT_dbl hg hh) (ginT_nth hg hs hh)
  have w := gsa14NatSelect hg hT hF true (gipOddParity hg hp)
  have eHead := gsa14NatEqTrans hg (gsa14NatEqL hg (gipHalfOdd hg hp)) (gsa14NatEqPairL hg hf ha)
  exact gsa14NatEqTrans hg (gipValueMap hg w)
    (gsa14NatEqTrans hg (gipValueOp hg hL hR) (gipSymbolValueMap hg eHead))

/-- Actual ORIGINAL term substitution, with all numeric fields unrestricted. -/
def gipSubTOpValue {g s f a : Tm} (hg : GinT g Con)
    (hs : GinT s (TmS g (giNatTy g))) (hf : GinT f (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) :
    gsa14NatEq g
      (gipValue g (gskSubTI g s (giSucc g (ginDblI g (gskPairI g f a))))) (gipSymbolValue g f) := by
  let t := giSucc g (ginDblI g (gskPairI g f a))
  let l := giSucc g (gskPairI g t (giZero g))
  have ht : GinT t (TmS g (giNatTy g)) := ginT_succ hg (ginT_dbl hg (gskT_pair hg hf ha))
  have hz := ginT_zero hg
  have hp := gskT_pair hg ht hz
  have hl : GinT l (TmS g (giNatTy g)) := ginT_succ hg hp
  have hr := gipSubFun_typed hg hs hl
  have hh := gskT_subHd hg hs hr (ginT_hd hg hl)
  have htail := gskT_apN hg hr (ginT_tl hg hl)
  have hcons := ginT_succ hg (gskT_pair hg hh htail)
  have eBody := (gseCongIfC giNatTy ginT_nat ginNatSub hg (.refl hz) (.refl hcons)
    (gslS_isZeroSucc hg hp) (ginT_isZero hg hl)).trans (gseS_ifFalseN hg hz hcons)
  have e0 := (gsiCongHd hg (gskT_subLc hg hs hl)
    ((gipSubFunSuccAp hg hs hl hl).trans eBody))
  have w0 := gsa14NatEqOf hg (gskT_subT hg hs ht) (ginT_hd hg hcons) e0
  have w1 : gsa14NatEq g (ginHdI g (giSucc g (gskPairI g (gskSubHdI g s (gipSubFun g s l)
      (ginHdI g l)) (gskApN g (gipSubFun g s l) (ginTlI g l)))))
      (gskSubHdI g s (gipSubFun g s l) (ginHdI g l)) :=
    ⟨ginT_hd hg hcons, hh, gsiUPFstBody g _ _, gsiT_HdConsBody hg hh htail⟩
  have wHead : gsa14NatEq g (ginHdI g l) t :=
    ⟨ginT_hd hg hl, ht, gsiUPFstBody g _ _, gsiT_HdConsBody hg ht hz⟩
  have w2 := gipSubHdMap hg hs hr wHead
  exact gsa14NatEqTrans hg (gipValueMap hg (gsa14NatEqTrans hg w0 (gsa14NatEqTrans hg w1 w2)))
    (gipSubHdOpValue hg hs hr hf ha)

end Gat
end TreeCalculus
