/-
# Uniform internal acceptance for the empty-telescope problem

The empty branch ignores both the presentation and the preceding checker.
Consequently the open successor-fuel equation holds with arbitrary natural
terms, and supplies one closed internal proof term with two binders.

* **`gsa14ChkEmpty`**: in every well-formed internal context,
  `chk (succ n) p · 0 = true` is a derivable Boolean equation.
* **`gsa14EmptyPf_typed`**: one actual closed term has type
  `Π n p. Id Bool (chk (succ n) p · 0) true` in `giPres`.
* **`gsa14EmptyAbsorbPf_typed`**: one actual closed term proves fuel absorption
  at every positive fuel for the empty problem, uniformly in the presentation.

Not proved here. General checker monotonicity at arbitrary problem codes, or
monoid-fragment soundness. The absorption term here is restricted to problem
zero and successor fuel; it does not establish the requested general theorem.
-/
import TreeCalculus.GatSelfAcceptClosed

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Empty acceptance at all positive fuel, for arbitrary open natural terms. -/
theorem gsa14ChkEmpty {g n p : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hp : GinT p (TmS g (giNatTy g))) :
    GinE (gskApB g (gskChkI g (giSucc g n) p) (giZero g)) (ginTt g) (TmS g (ginBo g)) := by
  have hH := gslT_EH hg
  have hK : GinT (ginEK g) Con := ginT_NE hH
  have hr := gskT_chk hg hn hp
  let τ := pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (gskChkI g n p)
  have hτ : GinT τ (Sub g (ginEH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_NB (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hr (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hn)).symm)
  have h0 := ginT_zero hg
  have e1 := (gslCongApl hg (gsk2_chkSucc hg hp hn) (.refl h0) h0).trans
    (gsa14SubLamApp hg hH hτ (gskT_chkBody hg hp) h0)
  have hκ := ginT_comp hg (ginT_NE hg) hK (ginT_sgN hg h0) (gslT_LN hg hH hτ)
  exact e1.trans (gsa14StepEmptySub hg hK hκ (gskT_chkP hg hp)
    (fun ha => gskT_apB hK (gskT_chkR hg) ha) (gslT_EB hg) (gslS_bAt hg hg hτ h0))

/-- The explicit empty-acceptance identity type. -/
def gsa14EmptyF (g n p : Tm) : Tm :=
  giIdTy g (ginBo g) (gskApB g (gskChkI g (giSucc g n) p) (giZero g)) (ginTt g)

/-- One term with two natural binders, with an explicitly named type. -/
def gsa14EmptyPf : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (gsa14EmptyF giG2 giVa giVb))
    (Examples.TT.lamTm giG1 giN1 (gsa14EmptyF giG2 giVa giVb)
      (giRefl giG2 (ginBo giG2) (ginTt giG2)))
def gsa14EmptyTy : Tm :=
  Examples.TT.piTy Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (gsa14EmptyF giG2 giVa giVb))

/-- This is one uniform object proof term, not a family indexed by numerals. -/
theorem gsa14EmptyPf_typed : GinT gsa14EmptyPf (TmS Examples.TT.emp gsa14EmptyTy) := by
  have hG := ginT_G2
  have hchk := gskT_apB hG (gskT_chk hG (ginT_succ hG ginT_Va) ginT_Vb) (ginT_zero hG)
  have hF : GinT (gsa14EmptyF giG2 giVa giVb) (Ty giG2) :=
    ginT_id hG (ginT_bool hG) hchk (ginT_true hG)
  have eF := ginCongId hG (ginT_bool hG) (gsa14ChkEmpty hG ginT_Va ginT_Vb) (.refl (ginT_true hG))
  have hproof := ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_true hG)) eF.symm
  exact ginT_lam ginT_emp (ginT_nat ginT_emp)
    (ginT_pi ginT_G1 (ginT_nat ginT_G1) hF)
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) hF hproof)

/-- Boolean absorption at the empty problem and positive fuel. -/
def gsa14EmptyAbsorbF (g n p : Tm) : Tm :=
  let a := gskApB g (gskChkI g (giSucc g n) p) (giZero g)
  let b := gskApB g (gskChkI g (giSucc g (giSucc g n)) p) (giZero g)
  giIdTy g (ginBo g) (gskAnd (gskAlgT g) a b) a

def gsa14EmptyAbsorbPf : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (gsa14EmptyAbsorbF giG2 giVa giVb))
    (Examples.TT.lamTm giG1 giN1 (gsa14EmptyAbsorbF giG2 giVa giVb)
      (giRefl giG2 (ginBo giG2) (ginTt giG2)))
def gsa14EmptyAbsorbTy : Tm :=
  Examples.TT.piTy Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (gsa14EmptyAbsorbF giG2 giVa giVb))

/-- A single object term proves this explicitly restricted absorption statement. -/
theorem gsa14EmptyAbsorbPf_typed :
    GinT gsa14EmptyAbsorbPf (TmS Examples.TT.emp gsa14EmptyAbsorbTy) := by
  have hG := ginT_G2
  have hN := ginT_succ hG ginT_Va
  have hA := gskT_apB hG (gskT_chk hG hN ginT_Vb) (ginT_zero hG)
  have hB := gskT_apB hG (gskT_chk hG (ginT_succ hG hN) ginT_Vb) (ginT_zero hG)
  have ea := gsa14ChkEmpty hG ginT_Va ginT_Vb
  have eb := gsa14ChkEmpty hG hN ginT_Vb
  have eand := (gslCongIf hG eb (.refl (ginT_false hG)) ea hA).trans
    (gseS_ifTrueB hG (ginT_true hG) (ginT_false hG))
  have hF : GinT (gsa14EmptyAbsorbF giG2 giVa giVb) (Ty giG2) :=
    ginT_id hG (ginT_bool hG) (gskT_ifB hG hA hB (ginT_false hG)) hA
  have eF := ginCongId hG (ginT_bool hG) eand ea
  have hproof := ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_true hG)) eF.symm
  exact ginT_lam ginT_emp (ginT_nat ginT_emp)
    (ginT_pi ginT_G1 (ginT_nat ginT_G1) hF)
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) hF hproof)

end Gat
end TreeCalculus
