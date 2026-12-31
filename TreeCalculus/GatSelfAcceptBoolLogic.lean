/-
# Internal conjunction truth rules

These are actual functions between identity types. Their finite dependent
Boolean case proofs keep open Boolean operands as object variables.

* **`gsa14AndRight_typed`** extracts the right conjunct's truth.
* **`gsa14AndIntro_typed`** constructs conjunction truth from both operands.

Not proved here. General internal checker monotonicity or fragment soundness.
-/
import TreeCalculus.GatSelfAcceptBool

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Truth of a conjunction implies truth of the right operand. -/
def gsa14AndRightF (g a b : Tm) : Tm :=
  gseArr g (gsa14Truth g (gskAnd (gskAlgT g) a b)) (gsa14Truth g b)
def gsa14AndRightM (g b : Tm) : Tm :=
  gsa14AndRightF (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b)
def gsa14AndRightT (g b : Tm) : Tm :=
  let A := gsa14Truth g b
  gseLamA g A A (qS g A)
def gsa14AndRightFf (g b : Tm) : Tm :=
  let A := gsa14Truth g (ginFf g)
  let E := ext g A
  gseLamA g A (gsa14Truth g b)
    (gsa14ExB E (gseWkB g A b) (ginTt E) (qS g A))
def gsa14AndRight (g a b : Tm) : Tm :=
  Examples.TT.ifTm g (gsa14AndRightM g b) (gsa14AndRightT g b) (gsa14AndRightFf g b) a

/-- Both operands' truth implies the conjunction's truth. -/
def gsa14AndIntroF (g a b : Tm) : Tm :=
  gseArr g (gsa14Truth g a)
    (gseArr g (gsa14Truth g b) (gsa14Truth g (gskAnd (gskAlgT g) a b)))
def gsa14AndIntroM (g b : Tm) : Tm :=
  gsa14AndIntroF (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b)
def gsa14AndIntroT (g b : Tm) : Tm :=
  let A := gsa14Truth g (ginTt g)
  let E := ext g A
  let B := gsa14Truth E (gseWkB g A b)
  gseLamA g A (gseArr g (gsa14Truth g b) (gsa14Truth g b))
    (gseLamA E B B (qS E B))
def gsa14AndIntroFf (g b : Tm) : Tm :=
  let A := gsa14Truth g (ginFf g)
  let E := ext g A
  let B := gsa14Truth E (gseWkB g A b)
  let C := gsa14Truth E (ginFf E)
  gseLamA g A (gseArr g (gsa14Truth g b) (gsa14Truth g (ginFf g)))
    (gseLamA E B C (gseWk E B C (qS g A)))
def gsa14AndIntro (g a b : Tm) : Tm :=
  Examples.TT.ifTm g (gsa14AndIntroM g b) (gsa14AndIntroT g b) (gsa14AndIntroFf g b) a

/-- Natural families indexed by two arbitrary Boolean terms. -/
structure gsa14BFam2 (F : Tm → Tm → Tm → Tm) : Prop where
  ty : ∀ {g a b}, GinT g Con → GinT a (TmS g (ginBo g)) → GinT b (TmS g (ginBo g)) → GinT (F g a b) (Ty g)
  sub : ∀ {g d s a b}, GinT g Con → GinT d Con → GinT s (Sub g d) →
    GinT a (TmS d (ginBo d)) → GinT b (TmS d (ginBo d)) →
    GinE (tySub g d (F d a b) s) (F g (gsa14SB g d s a) (gsa14SB g d s b)) (Ty g)
  cong : ∀ {g a b a' b'}, GinT g Con → GinT a (TmS g (ginBo g)) →
    GinE a a' (TmS g (ginBo g)) → GinE b b' (TmS g (ginBo g)) → GinE (F g a b) (F g a' b') (Ty g)

section
variable {g d s a b a' b' ct cf : Tm} {F : Tm → Tm → Tm → Tm}

theorem gsa14BCase2_at (hF : gsa14BFam2 F) (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinE (tySub g (Examples.TT.boolE g)
      (F (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b)) (Examples.TT.sgB g a))
      (F g a b) (Ty g) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB ha
  exact (hF.sub hg hE hs (ginT_qB hg) (gseT_wkB hg hB hb)).trans
    (hF.cong hg (gslT_subB hg hE hs (ginT_qB hg)) (gseS_qB hg ha) (gseS_wkSgB hg hB hb ha))

theorem gsa14BCase2_typed (hF : gsa14BFam2 F) (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g)))
    (hct : GinT ct (TmS g (F g (ginTt g) b))) (hcf : GinT cf (TmS g (F g (ginFf g) b))) :
    GinT (Examples.TT.ifTm g
      (F (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b)) ct cf a)
      (TmS g (F g a b)) :=
  ginConv hg (ginT_if hg (hF.ty (ginT_ext hg (ginT_bool hg)) (ginT_qB hg)
    (gseT_wkB hg (ginT_bool hg) hb))
    (ginConv hg hct (gsa14BCase2_at hF hg (ginT_true hg) hb).symm)
    (ginConv hg hcf (gsa14BCase2_at hF hg (ginT_false hg) hb).symm) ha)
    (gsa14BCase2_at hF hg ha hb)

theorem gsa14AndRight_fam : gsa14BFam2 gsa14AndRightF where
  ty := fun hg ha hb => gseT_arr hg (gsa14Truth_typed hg (gskT_ifB hg ha hb (ginT_false hg)))
    (gsa14Truth_typed hg hb)
  sub := fun hg hd hs ha hb =>
    (gseS_arrSub hg hd hs (gsa14Truth_typed hd (gskT_ifB hd ha hb (ginT_false hd)))
      (gsa14Truth_typed hd hb)).trans
      (gseCongArr hg ((gsa14Truth_sub hg hd hs (gskT_ifB hd ha hb (ginT_false hd))).trans
        (gsa14Truth_cong hg (gsa14And_sub hg hd hs ha hb))) (gsa14Truth_sub hg hd hs hb))
  cong := fun hg ha ea eb => gseCongArr hg
    (gsa14Truth_cong hg (gslCongIf hg eb (.refl (ginT_false hg)) ea ha)) (gsa14Truth_cong hg eb)

theorem gsa14AndRight_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14AndRight g a b) (TmS g (gsa14AndRightF g a b)) := by
  have hB := ginT_bool hg
  have hT := ginT_true hg
  have hF := ginT_false hg
  have hA := gsa14Truth_typed hg hb
  have hct := gseT_lamA hg hA hA (ginT_q hg hA)
  have eT := gseCongArr hg (gsa14Truth_cong hg (gseS_ifTrueB hg hb hF)) (.refl hA)
  have hA0 := gsa14Truth_typed hg hF
  have hE := ginT_ext hg hA0
  have hp := ginT_p hg hA0
  have eH := (gsa14Truth_sub hE hg hp hF).trans (gsa14Truth_cong hE (gslS_falseSub hE hg hp))
  have hH := ginConv hE (ginT_q hg hA0) eH
  have hx := gsa14ExB_typed hE (gseT_wkB hg hA0 hb) (ginT_true hE) hH
  have hcf := gseT_lamA hg hA0 hA (ginConv hE hx (gsa14Truth_sub hE hg hp hb).symm)
  have eF := gseCongArr hg (gsa14Truth_cong hg (gslS_ifFalse hg hb hF)) (.refl hA)
  exact gsa14BCase2_typed gsa14AndRight_fam hg ha hb
    (ginConv hg hct eT.symm) (ginConv hg hcf eF.symm)

theorem gsa14AndIntro_fam : gsa14BFam2 gsa14AndIntroF where
  ty := fun hg ha hb => gseT_arr hg (gsa14Truth_typed hg ha)
    (gseT_arr hg (gsa14Truth_typed hg hb) (gsa14Truth_typed hg (gskT_ifB hg ha hb (ginT_false hg))))
  sub := fun hg hd hs ha hb =>
    (gseS_arrSub hg hd hs (gsa14Truth_typed hd ha)
      (gseT_arr hd (gsa14Truth_typed hd hb) (gsa14Truth_typed hd (gskT_ifB hd ha hb (ginT_false hd))))).trans
      (gseCongArr hg (gsa14Truth_sub hg hd hs ha)
        ((gseS_arrSub hg hd hs (gsa14Truth_typed hd hb)
          (gsa14Truth_typed hd (gskT_ifB hd ha hb (ginT_false hd)))).trans
          (gseCongArr hg (gsa14Truth_sub hg hd hs hb)
            ((gsa14Truth_sub hg hd hs (gskT_ifB hd ha hb (ginT_false hd))).trans
              (gsa14Truth_cong hg (gsa14And_sub hg hd hs ha hb))))))
  cong := fun hg ha ea eb => gseCongArr hg (gsa14Truth_cong hg ea)
    (gseCongArr hg (gsa14Truth_cong hg eb)
      (gsa14Truth_cong hg (gslCongIf hg eb (.refl (ginT_false hg)) ea ha)))

theorem gsa14AndIntro_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14AndIntro g a b) (TmS g (gsa14AndIntroF g a b)) := by
  have hT := ginT_true hg
  have hF := ginT_false hg
  have htb := gsa14Truth_typed hg hb
  have htt := gsa14Truth_typed hg hT
  have htf := gsa14Truth_typed hg hF
  have hE := ginT_ext hg htt
  have hp := ginT_p hg htt
  have hBw := gsa14Truth_typed hE (gseT_wkB hg htt hb)
  have hi := gseT_lamA hE hBw hBw (ginT_q hE hBw)
  have eI := (gseS_arrSub hE hg hp htb htb).trans
    (gseCongArr hE (gsa14Truth_sub hE hg hp hb) (gsa14Truth_sub hE hg hp hb))
  have hct := gseT_lamA hg htt (gseT_arr hg htb htb) (ginConv hE hi eI.symm)
  have eT := gseCongArr hg (.refl htt)
    (gseCongArr hg (.refl htb) (gsa14Truth_cong hg (gseS_ifTrueB hg hb hF)))
  have hE0 := ginT_ext hg htf
  have hp0 := ginT_p hg htf
  have hBw0 := gsa14Truth_typed hE0 (gseT_wkB hg htf hb)
  have hC := gsa14Truth_typed hE0 (ginT_false hE0)
  have eH := (gsa14Truth_sub hE0 hg hp0 hF).trans (gsa14Truth_cong hE0 (gslS_falseSub hE0 hg hp0))
  have hH := ginConv hE0 (ginT_q hg htf) eH
  have hi0 := gseT_lamA hE0 hBw0 hC (gseT_wk hE0 hBw0 hC hH)
  have eI0 := (gseS_arrSub hE0 hg hp0 htb htf).trans
    (gseCongArr hE0 (gsa14Truth_sub hE0 hg hp0 hb) eH)
  have hcf := gseT_lamA hg htf (gseT_arr hg htb htf) (ginConv hE0 hi0 eI0.symm)
  have eF := gseCongArr hg (.refl htf)
    (gseCongArr hg (.refl htb) (gsa14Truth_cong hg (gslS_ifFalse hg hb hF)))
  exact gsa14BCase2_typed gsa14AndIntro_fam hg ha hb
    (ginConv hg hct eT.symm) (ginConv hg hcf eF.symm)

end
end Gat
end TreeCalculus
