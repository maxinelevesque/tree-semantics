/-
# Positive-fuel empty acceptance by the whole closed checker

The entire recursion and the actual three-lambda `gskChkF` are connected here,
using object substitution and beta equations rather than set-model evaluation.

* **`gsa14ChkEmptySub`**: the checker applied to problem zero is derivably true
  whenever its substituted fuel is a successor.
* **`gsa14WholeEmpty`**: the literal closed `gskChkF`, applied to fuel one,
  any numeral presentation code, and zero, is derivably true in `giPres`.

Not proved here. Acceptance of recursive derivations, an all-code numeral
computation schema, uniform internal monotonicity, or monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptEmpty
import TreeCalculus.GatSelfAcceptBeta

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Composition and substitution at the closed function type `ℕ → Bool`. -/
def gsa14CompCtx : Ctx :=
  [Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2), TmS (v 2) (ginNB (v 2))]

set_option maxHeartbeats 0 in
theorem gsa14CompNB_c : gseOK gsa14CompCtx
    (tmSub (v 0) (v 1) (ginNB (v 1))
      (tmSub (v 1) (v 2) (ginNB (v 2)) (v 5) (v 4)) (v 3))
    (tmSub (v 0) (v 2) (ginNB (v 2)) (v 5) (compS (v 0) (v 1) (v 2) (v 3) (v 4)))
    (TmS (v 0) (ginNB (v 0))) := by
  unfold gseOK
  decide +kernel

section
variable {g h d s t f u p n m x : Tm}

theorem gsa14SubNBT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) :
    GinT (tmSub g d (ginNB d) f s) (TmS g (ginNB g)) :=
  ginConv hg (ginT_tmSub hg hd (ginT_NB hd) hf hs) (ginNBSub hg hd hs)

theorem gsa14CompNB (hg : GinT g Con) (hh : GinT h Con) (hd : GinT d Con)
    (hs : GinT s (Sub g h)) (ht : GinT t (Sub h d)) (hf : GinT f (TmS d (ginNB d))) :
    GinE (tmSub g h (ginNB h) (tmSub h d (ginNB d) f t) s)
      (tmSub g d (ginNB d) f (compS g h d s t)) (TmS g (ginNB g)) :=
  ginStepInst gsa14CompNB_c [g, h, d, s, t, f]
    (.argsCons hg (.argsCons hh (.argsCons hd (.argsCons hs (.argsCons ht (.argsCons hf
      (.argsNil .teleNil)))))))

/-- Application of a substituted literal lambda, with its composed substitution. -/
theorem gsa14SubLamApp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS (giNE d) (ginBo (giNE d)))) (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApB g (tmSub g d (ginNB d)
      (Examples.TT.lamTm d (giNatTy d) (ginBo (giNE d)) t) s) u)
      (gsa14SB g (giNE d)
        (compS g (giNE g) (giNE d) (giSgN g u) (gslLN g d s)) t)
      (TmS g (ginBo g)) := by
  have hgN := ginT_NE hg
  have hdN := ginT_NE hd
  have hρ := gslT_LN hg hd hs
  have ht' := gslT_subB hgN hdN hρ ht
  have e1 := gslCongApl hg (gslS_lamSub hg hd hs ht) (.refl hu) hu
  have e2 := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hgN) ht' hu)
    (ginBoolSub hg hgN (ginT_sgN hg hu))
  exact e1.trans (e2.trans (gslS_compB hg hdN hρ ht hu))

/-- Empty acceptance through the actual recursor, under any typed substitution. -/
theorem gsa14ChkEmptySub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hp : GinT p (TmS d (giNatTy d)))
    (hx : GinT x (TmS d (giNatTy d))) (hm : GinT m (TmS g (giNatTy g)))
    (en : GinE (gsa14SN g d s n) (giSucc g m) (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) (giZero g) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gskApB d (gskChkI d n p) x)) (ginTt g) (TmS g (ginBo g)) := by
  have hdN := ginT_NE hd
  have hHd := gslT_EH hd
  have hKd : GinT (ginEK d) Con := ginT_NE hHd
  have hHg := gslT_EH hg
  have hbody := gskT_chkBody hd hp
  have hb : GinT (gskChkBase d) (TmS d (ginNB d)) :=
    ginT_lam hd (ginT_nat hd) (ginT_bool hdN) (ginT_false hdN)
  have hstep : GinT (gskChkStep d p) (TmS (ginEH d) (ginNB (ginEH d))) :=
    ginT_lam hHd (ginT_nat hHd) (ginT_bool hKd) hbody
  have hLL := gslT_LL hg hd hs
  have hb' := gsa14SubNBT hg hd hs hb
  have hstep' := gsa14SubNBT hHg hHd hLL hstep
  have hn' := gslT_subN hg hd hs hn
  have hx' := gslT_subN hg hd hs hx
  let zz := tmSub g d (ginNB d) (gskChkBase d) s
  let st := tmSub (ginEH g) (ginEH d) (ginNB (ginEH d)) (gskChkStep d p) (gslLL g d s)
  let rr := giRec g (ginNB (giNE g)) zz st m
  have hrr : GinT rr (TmS g (ginNB g)) := ginT_recC ginNB ginT_NB ginNBSub hg hb' hstep' hm
  let τ := pair g (giNE g) (ginNB (giNE g)) (giSgN g m) rr
  have hτ : GinT τ (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hm)
      (ginConv hg hrr (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hm)).symm)
  let ρ := compS g (ginEH g) (ginEH d) τ (gslLL g d s)
  have hρ : GinT ρ (Sub g (ginEH d)) := ginT_comp hg hHg hHd hτ hLL
  have eRec := (gslS_recSub hg hd hs hb hstep hn).trans
    ((gslCongRec ginNB ginT_NB ginNBSub hg (.refl hb') (.refl hstep') en hn').trans
      ((gslS_recSucc hg hb' hstep' hm).trans (gsa14CompNB hg hHg hHd hτ hLL hstep)))
  have eAp := (gslAplSubNB hg hd hs (gskT_chk hd hn hp) hx).trans
    ((gslCongApl hg eRec (.refl hx') hx').trans (gsa14SubLamApp hg hHd hρ hbody hx'))
  have hκ := ginT_comp hg (ginT_NE hg) hKd (ginT_sgN hg hx') (gslT_LN hg hHd hρ)
  have eX := (gslS_bAt hg hd hρ hx').trans ex
  have eBody := gsa14StepEmptySub hg hKd hκ (gskT_chkP hd hp)
    (fun ha => gskT_apB hKd (gskT_chkR hd) ha) (gslT_EB hd) eX
  exact eAp.trans eBody

end

/-- The simultaneous closed substitution is well typed. -/
theorem gsa14Args3T {n p x : Tm}
    (hn : GinT n (TmS Examples.TT.emp giN0)) (hp : GinT p (TmS Examples.TT.emp giN0))
    (hx : GinT x (TmS Examples.TT.emp giN0)) : GinT (gsa14Args3 n p x) (Sub Examples.TT.emp ginG3) := by
  have h1 := ginT_sgN ginT_emp hn
  have h2 := ginT_pair ginT_emp ginT_G1 (ginT_nat ginT_G1) h1
    (ginConv ginT_emp hp (ginNatSub ginT_emp ginT_G1 h1).symm)
  exact ginT_pair ginT_emp ginT_G2 (ginT_nat ginT_G2) h2
    (ginConv ginT_emp hx (ginNatSub ginT_emp ginT_G2 h2).symm)

def gsa14ArgCtx : Ctx :=
  [TmS Examples.TT.emp giN0, TmS Examples.TT.emp giN0, TmS Examples.TT.emp giN0]

set_option maxHeartbeats 0 in
theorem gsa14ArgA_c : gseOK gsa14ArgCtx
    (gsa14SN Examples.TT.emp ginG3 (gsa14Args3 (v 0) (v 1) (v 2)) ginV3a)
    (v 0) (TmS Examples.TT.emp giN0) := by unfold gseOK; decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14ArgB_c : gseOK gsa14ArgCtx
    (gsa14SN Examples.TT.emp ginG3 (gsa14Args3 (v 0) (v 1) (v 2)) ginV3b)
    (v 1) (TmS Examples.TT.emp giN0) := by unfold gseOK; decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14ArgC_c : gseOK gsa14ArgCtx
    (gsa14SN Examples.TT.emp ginG3 (gsa14Args3 (v 0) (v 1) (v 2)) ginV3c)
    (v 2) (TmS Examples.TT.emp giN0) := by unfold gseOK; decide +kernel

/-- The actual whole closed checker accepts the zero-coded empty telescope. -/
theorem gsa14WholeEmpty (p : Nat) :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp 1) (giNum Examples.TT.emp p) (giNum Examples.TT.emp 0))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hn := ginT_num ginT_emp 1
  have hp := ginT_num ginT_emp p
  have hx := ginT_num ginT_emp 0
  have hargs : Derivable giPres (.args []
      [giNum Examples.TT.emp 1, giNum Examples.TT.emp p, giNum Examples.TT.emp 0]
      [giNum Examples.TT.emp 1, giNum Examples.TT.emp p, giNum Examples.TT.emp 0] gsa14ArgCtx) :=
    .argsCons hn (.argsCons hp (.argsCons hx (.argsNil .teleNil)))
  have en := ginStepInst gsa14ArgA_c _ hargs
  have ex := ginStepInst gsa14ArgC_c _ hargs
  have e1 := gsa14Close3 (gskT_apB ginT_G3 (gskT_chk ginT_G3 ginT_V3a ginT_V3b) ginT_V3c) hn hp hx
  have e2 := gsa14ChkEmptySub ginT_emp ginT_G3 (gsa14Args3T hn hp hx)
    ginT_V3a ginT_V3b ginT_V3c (ginT_zero ginT_emp) en ex
  exact e1.trans e2

/-- The code of every presentation can be used in the actual empty acceptance. -/
theorem gsa14TeleNil (P : Pres) :
    GinE (gsa14Apply3 gskChkF (giNum Examples.TT.emp 1) (giNum Examples.TT.emp (gskCodePres P))
      (giNum Examples.TT.emp (gskProb (.tele [] []) .teleNil)))
      (ginTt Examples.TT.emp) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14WholeEmpty (gskCodePres P)

end Gat
end TreeCalculus
