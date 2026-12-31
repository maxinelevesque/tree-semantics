/-
# The actual checker is natural at arbitrary open arguments

This assembles the full dispatch relation beneath the literal lambda and
recursor binders. Fuel, presentation, and problem remain open natural terms.

* **`gsa14OpenChk`** and **`gsa14OpenChkAp`** are derivable substitution
  equations for the actual complete internal checker, with arbitrary
  derivably equal target arguments.

Not proved here. The uniform internal monotonicity term or internal
monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenRel

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The three actual lifts into the Boolean checker body. -/
def gsa14BTriple (g d s : Tm) : Tm := gslLN (ginEH g) (ginEH d) (gslLL g d s)

set_option maxHeartbeats 2000000 in
theorem gsa14OpenChkP_c : check giPres
    (ginStepJ ginSubN
      (gsa14SN (ginEK (v 0)) (ginEK (v 1)) (gsa14BTriple (v 0) (v 1) (v 2)) (gskChkP (v 1) (v 3)))
      (gskChkP (v 0) (gsa14SN (v 0) (v 1) (v 2) (v 3)))
      (TmS (ginEK (v 0)) (giNatTy (ginEK (v 0)))))
    (ginStepD ginSubN
      (gsa14SN (ginEK (v 0)) (ginEK (v 1)) (gsa14BTriple (v 0) (v 1) (v 2)) (gskChkP (v 1) (v 3)))
      (gskChkP (v 0) (gsa14SN (v 0) (v 1) (v 2) (v 3)))
      (TmS (ginEK (v 0)) (giNatTy (ginEK (v 0))))) = true := by decide +kernel

section
variable {g d s n p x n' p' x' : Tm}

theorem gsa14OpenChkP (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (giNatTy d))) :
    GinE (gsa14SN (ginEK g) (ginEK d) (gsa14BTriple g d s) (gskChkP d p))
      (gskChkP g (gsa14SN g d s p)) (TmS (ginEK g) (giNatTy (ginEK g))) :=
  ginStepInst gsa14OpenChkP_c [g, d, s, p]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hp (.argsNil .teleNil)))))

theorem gsa14ChkPCong (hg : GinT g Con) (ep : GinE p p' (TmS g (giNatTy g))) :
    GinE (gskChkP g p) (gskChkP g p') (TmS (ginEK g) (giNatTy (ginEK g))) :=
  gseCongWkN (gslT_EH hg) (ginT_nat (gslT_EH hg))
    (gseCongWkN (ginT_NE hg) (ginT_NB (ginT_NE hg)) (gseCongWkN hg (ginT_nat hg) ep))

theorem gsa14OpenChkStep (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (giNatTy d)))
    (ep : GinE (gsa14SN g d s p) p' (TmS g (giNatTy g))) :
    GinE (gsa14BSub (ginEH g) (ginEH d) (gslLL g d s) (gskChkStep d p))
      (gskChkStep g p') (TmS (ginEH g) (ginNB (ginEH g))) := by
  have hHg := gslT_EH hg
  have hHd := gslT_EH hd
  have hKg := ginT_NE hHg
  have hKd := ginT_NE hHd
  have hLL := gslT_LL hg hd hs
  have hκ := gslT_LN hHg hHd hLL
  have eP := (gsa14OpenChkP hg hd hs hp).trans (gsa14ChkPCong hg ep)
  have eX := gslS_qLift hHg hHd hLL
  have ebody := gsa14StepSub hKg hKd hκ (gskT_chkP hd hp) (gslT_EB hd) eP eX
    (r := gskApB (ginEK d) (gskChkR d)) (r' := gskApB (ginEK g) (gskChkR g))
    (fun ha ea => ⟨gskT_apB hKd (gskT_chkR hd) ha,
      (gslAplSubNB hKg hKd hκ (gskT_chkR hd) ha).trans
        (gslCongApl hKg (gslS_rpSub hg hd hs) ea (gslT_subN hKg hKd hκ ha))⟩)
  exact (gslS_lamSub hHg hHd hLL (gskT_chkBody hd hp)).trans (gslCongLam hHg ebody)

theorem gsa14OpenChkBase (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14BSub g d s (gskChkBase d)) (gskChkBase g) (TmS g (ginNB g)) :=
  (gslS_lamSub hg hd hs (ginT_false (ginT_NE hd))).trans
    (gslCongLam hg (gslS_falseSub (ginT_NE hg) (ginT_NE hd) (gslT_LN hg hd hs)))

/-- Arbitrary open fuel and presentation: the literal recursor substitution law. -/
theorem gsa14OpenChk (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hp : GinT p (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (ep : GinE (gsa14SN g d s p) p' (TmS g (giNatTy g))) :
    GinE (gsa14BSub g d s (gskChkI d n p)) (gskChkI g n' p') (TmS g (ginNB g)) := by
  have hbase := ginT_lam hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) (ginT_false (ginT_NE hd))
  have hstep := ginT_lam (gslT_EH hd) (ginT_nat (gslT_EH hd))
    (ginT_bool (ginT_NE (gslT_EH hd))) (gskT_chkBody hd hp)
  exact (gslS_recSub hg hd hs hbase hstep hn).trans
    (gslCongRec ginNB ginT_NB ginNBSub hg (gsa14OpenChkBase hg hd hs)
      (gsa14OpenChkStep hg hd hs hp ep) en (gslT_subN hg hd hs hn))

/-- The complete applied checker commutes with open substitution in all inputs. -/
theorem gsa14OpenChkAp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hp : GinT p (TmS d (giNatTy d)))
    (hx : GinT x (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (ep : GinE (gsa14SN g d s p) p' (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gskApB d (gskChkI d n p) x))
      (gskApB g (gskChkI g n' p') x') (TmS g (ginBo g)) :=
  (gslAplSubNB hg hd hs (gskT_chk hd hn hp) hx).trans
    (gslCongApl hg (gsa14OpenChk hg hd hs hn hp en ep) ex (gslT_subN hg hd hs hx))

end
end Gat
end TreeCalculus
