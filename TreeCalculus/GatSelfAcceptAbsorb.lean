/-
# One closed internal fuel-absorption theorem for the actual checker

Boolean case elimination converts the internal truth-implication function
into the required absorption identity. The implication function itself is
constructed by the actual dependent natural-number eliminator.

* **`gsa14FuelMonoPf_typed`**: one actual closed term has type
  `Π n p x. Id Bool (and (chk n p x) (chk (succ n) p x)) (chk n p x)`.

Not proved here. Internal monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptMonoInd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The requested Boolean absorption identity at two arbitrary values. -/
def gsa14AbsF (g a b : Tm) : Tm := giIdTy g (ginBo g) (gskAnd (gskAlgT g) a b) a

theorem gsa14Abs_fam : gsa14BFam2 gsa14AbsF where
  ty := fun hg ha hb => ginT_id hg (ginT_bool hg) (gskT_ifB hg ha hb (ginT_false hg)) ha
  sub := fun hg hd hs ha hb =>
    (gseS_idSubBB hg hd hs (gskT_ifB hd ha hb (ginT_false hd)) ha).trans
      (ginCongId hg (ginT_bool hg) (gsa14And_sub hg hd hs ha hb) (.refl (gslT_subB hg hd hs ha)))
  cong := fun hg ha ea eb => ginCongId hg (ginT_bool hg)
    (gslCongIf hg eb (.refl (ginT_false hg)) ea ha) ea

/-- An internal implication function suffices for the Boolean absorption identity. -/
def gsa14AbsGoal (g a b : Tm) : Tm := gseArr g (gsa14MonoF g a b) (gsa14AbsF g a b)

theorem gsa14AbsGoal_fam : gsa14BFam2 gsa14AbsGoal where
  ty := fun hg ha hb => gseT_arr hg (gsa14MonoF_typed hg ha hb) (gsa14Abs_fam.ty hg ha hb)
  sub := fun hg hd hs ha hb =>
    (gseS_arrSub hg hd hs (gsa14MonoF_typed hd ha hb) (gsa14Abs_fam.ty hd ha hb)).trans
      (gseCongArr hg (gsa14MonoF_sub hg hd hs ha hb) (gsa14Abs_fam.sub hg hd hs ha hb))
  cong := fun hg ha ea eb => gseCongArr hg (gsa14MonoF_cong hg ea eb) (gsa14Abs_fam.cong hg ha ea eb)

/-- At a true left operand, apply the implication function to reflexive truth. -/
def gsa14AbsT (g b : Tm) : Tm :=
  let A := gsa14MonoF g (ginTt g) b
  let E := ext g A
  gseLamA g A (gsa14Truth g b)
    (gseAplA E (gsa14Truth E (ginTt E)) (gsa14Truth E (gseWkB g A b)) (qS g A)
      (giRefl E (ginBo E) (ginTt E)))
/-- At a false left operand, the absorption equation computes to reflexivity. -/
def gsa14AbsFf (g b : Tm) : Tm :=
  let A := gsa14MonoF g (ginFf g) b
  let E := ext g A
  gseLamA g A (giIdTy g (ginBo g) (ginFf g) (ginFf g)) (giRefl E (ginBo E) (ginFf E))
def gsa14AbsCase (g a b : Tm) : Tm :=
  Examples.TT.ifTm g
    (gsa14AbsGoal (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b))
    (gsa14AbsT g b) (gsa14AbsFf g b) a

section
variable {g a b f : Tm}

theorem gsa14AbsCase_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14AbsCase g a b) (TmS g (gsa14AbsGoal g a b)) := by
  have hT := ginT_true hg
  have hF := ginT_false hg
  have hB := ginT_bool hg
  have hA := gsa14MonoF_typed hg hT hb
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hBW := gseT_wkB hg hA hb
  have eA := (gsa14MonoF_sub hE hg hp hT hb).trans
    (gsa14MonoF_cong hE (gseTrueSub hE hg hp) (.refl hBW))
  have hFun := ginConv hE (ginT_q hg hA) eA
  have hOut := gseT_aplA hE (gsa14Truth_typed hE (ginT_true hE)) (gsa14Truth_typed hE hBW)
    hFun (ginT_refl hE (ginT_bool hE) (ginT_true hE))
  have hct := gseT_lamA hg hA (gsa14Truth_typed hg hb)
    (ginConv hE hOut (gsa14Truth_sub hE hg hp hb).symm)
  have eT := gseCongArr hg (.refl hA)
    (ginCongId hg hB (gseS_ifTrueB hg hb hF) (.refl hT))
  have hA0 := gsa14MonoF_typed hg hF hb
  have hE0 := ginT_ext hg hA0
  have hp0 := ginT_p hg hA0
  have hFF := ginT_id hg hB hF hF
  have eFF := (gseS_idSubBB hE0 hg hp0 hF hF).trans
    (ginCongId hE0 (ginT_bool hE0) (gslS_falseSub hE0 hg hp0) (gslS_falseSub hE0 hg hp0))
  have hcf := gseT_lamA hg hA0 hFF
    (ginConv hE0 (ginT_refl hE0 (ginT_bool hE0) (ginT_false hE0)) eFF.symm)
  have eF := gseCongArr hg (.refl hA0)
    (ginCongId hg hB (gslS_ifFalse hg hb hF) (.refl hF))
  exact gsa14BCase2_typed gsa14AbsGoal_fam hg ha hb
    (ginConv hg hct eT.symm) (ginConv hg hcf eF.symm)

/-- Apply the actual Boolean implication-to-absorption function. -/
def gsa14AbsorbApply (g a b f : Tm) : Tm :=
  gseAplA g (gsa14MonoF g a b) (gsa14AbsF g a b) (gsa14AbsCase g a b) f

theorem gsa14AbsorbApply_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g)))
    (hf : GinT f (TmS g (gsa14MonoF g a b))) :
    GinT (gsa14AbsorbApply g a b f) (TmS g (gsa14AbsF g a b)) :=
  gseT_aplA hg (gsa14MonoF_typed hg ha hb) (gsa14Abs_fam.ty hg ha hb)
    (gsa14AbsCase_typed hg ha hb) hf

end

/-- The requested absorption identity for the actual literal checker. -/
def gsa14FuelAbs (g n p x : Tm) : Tm :=
  gsa14AbsF g (gskApB g (gskChkI g n p) x) (gskApB g (gskChkI g (giSucc g n) p) x)

def gsa14FuelMonoBody : Tm :=
  gsa14AbsorbApply ginG3 (gskApB ginG3 (gskChkI ginG3 ginV3a ginV3b) ginV3c)
    (gskApB ginG3 (gskChkI ginG3 (giSucc ginG3 ginV3a) ginV3b) ginV3c)
    (gsa14MonoAllAp ginG3 ginV3a ginV3b ginV3c (gsa14MonoInd ginT_G3 ginV3a))

def gsa14FuelMonoPf : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (Examples.TT.piTy giG2 ginN2 (gsa14FuelAbs ginG3 ginV3a ginV3b ginV3c)))
    (Examples.TT.lamTm giG1 giN1 (Examples.TT.piTy giG2 ginN2 (gsa14FuelAbs ginG3 ginV3a ginV3b ginV3c))
      (Examples.TT.lamTm giG2 ginN2 (gsa14FuelAbs ginG3 ginV3a ginV3b ginV3c) gsa14FuelMonoBody))
def gsa14FuelMonoTy : Tm :=
  Examples.TT.piTy Examples.TT.emp giN0
    (Examples.TT.piTy giG1 giN1 (Examples.TT.piTy giG2 ginN2 (gsa14FuelAbs ginG3 ginV3a ginV3b ginV3c)))

/-- One actual closed internal theorem, uniform in all three natural inputs. -/
theorem gsa14FuelMonoPf_typed : GinT gsa14FuelMonoPf (TmS Examples.TT.emp gsa14FuelMonoTy) := by
  have hA := gskT_apB ginT_G3 (gskT_chk ginT_G3 ginT_V3a ginT_V3b) ginT_V3c
  have hB := gskT_apB ginT_G3 (gskT_chk ginT_G3 (ginT_succ ginT_G3 ginT_V3a) ginT_V3b) ginT_V3c
  have hI := gsa14MonoAllAp_typed ginT_G3 ginT_V3a ginT_V3b ginT_V3c
    (gsa14MonoInd_typed ginT_G3 ginT_V3a)
  have hBody := gsa14AbsorbApply_typed ginT_G3 hA hB hI
  have hF := gsa14Abs_fam.ty ginT_G3 hA hB
  have hPi2 := ginT_pi ginT_G2 (ginT_nat ginT_G2) hF
  have hPi1 := ginT_pi ginT_G1 (ginT_nat ginT_G1) hPi2
  exact ginT_lam ginT_emp (ginT_nat ginT_emp) hPi1
    (ginT_lam ginT_G1 (ginT_nat ginT_G1) hPi2 (ginT_lam ginT_G2 (ginT_nat ginT_G2) hF hBody))

end Gat
end TreeCalculus
