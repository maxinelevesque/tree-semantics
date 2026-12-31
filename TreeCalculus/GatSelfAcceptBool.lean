/-
# Boolean proof terms for positive checker calls

These helpers construct identity proofs in `giPres`; they do not infer an
object proof from a truth table in the set model.

* **`gsa14ExB_typed`**: an actual `J` term transports `false = true` to any
  Boolean identity.
* **`gsa14AndLeft_typed`**: a dependent Boolean case term extracts truth of
  the left operand from truth of a conjunction.

Not proved here. General internal checker monotonicity or fragment soundness.
-/
import TreeCalculus.GatSelfAcceptFull
import TreeCalculus.GatSelfEqVar

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Boolean truth as an identity type. -/
def gsa14Truth (g b : Tm) : Tm := giIdTy g (ginBo g) b (ginTt g)

/-- Select two arbitrary Boolean terms along the new Boolean variable. -/
def gsa14SelB (g a b : Tm) : Tm :=
  gskIfB (Examples.TT.boolE g) (qS g (ginBo g))
    (gseWkB g (ginBo g) b) (gseWkB g (ginBo g) a)
def gsa14SelBF (g a b : Tm) : Tm :=
  gseAtB g (ginBo g) (gsa14SelB g a b) (ginFf g)

/-- Explicit elimination of `Id Bool false true` into an arbitrary Boolean identity. -/
def gsa14ExB (g a b e : Tm) : Tm :=
  gsiTrB2 g (ginBo g) (ginFf g) (gsa14SelBF g a b) (gsa14SelB g a b)
    (giRefl g (ginBo g) (gsa14SelBF g a b)) (ginTt g) e

section
variable {g a b e u : Tm}

theorem gsa14SelB_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14SelB g a b) (TmS (Examples.TT.boolE g) (ginBo (Examples.TT.boolE g))) :=
  gskT_ifB (ginT_ext hg (ginT_bool hg)) (ginT_qB hg)
    (gseT_wkB hg (ginT_bool hg) hb) (gseT_wkB hg (ginT_bool hg) ha)

theorem gsa14SelB_at (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g)))
    (hu : GinT u (TmS g (ginBo g))) :
    GinE (gseAtB g (ginBo g) (gsa14SelB g a b) u) (gskIfB g u b a) (TmS g (ginBo g)) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hu
  exact (gslS_ifSub hg hE hs (gseT_wkB hg hB hb) (gseT_wkB hg hB ha) (ginT_qB hg)).trans
    (gslCongIf hg (gseS_wkSgB hg hB hb hu) (gseS_wkSgB hg hB ha hu)
      (gseS_qB hg hu) (gslT_subB hg hE hs (ginT_qB hg)))

theorem gsa14ExB_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g)))
    (he : GinT e (TmS g (giIdTy g (ginBo g) (ginFf g) (ginTt g)))) :
    GinT (gsa14ExB g a b e) (TmS g (giIdTy g (ginBo g) a b)) := by
  have hB := ginT_bool hg
  have hSel := gsa14SelB_typed hg ha hb
  have hF := gseT_atB hg hB hSel (ginT_false hg)
  have h1 := gsiT_trB2 hg hB (ginT_false hg) hF hSel
    (ginT_refl hg hB hF) (ginT_true hg) he
  have eF := (gsa14SelB_at hg ha hb (ginT_false hg)).trans (gslS_ifFalse hg hb ha)
  have eT := (gsa14SelB_at hg ha hb (ginT_true hg)).trans (gseS_ifTrueB hg hb ha)
  exact ginConv hg h1 (ginCongId hg hB eF eT)

end

/-- Truth of a conjunction implies truth of its left operand. -/
def gsa14AndLeftF (g a b : Tm) : Tm :=
  gseArr g (gsa14Truth g (gskAnd (gskAlgT g) a b)) (gsa14Truth g a)
def gsa14AndLeftM (g b : Tm) : Tm :=
  gsa14AndLeftF (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b)
def gsa14AndLeftT (g b : Tm) : Tm :=
  let A := gsa14Truth g (gskAnd (gskAlgT g) (ginTt g) b)
  gseLamA g A (gsa14Truth g (ginTt g))
    (giRefl (ext g A) (ginBo (ext g A)) (ginTt (ext g A)))
def gsa14AndLeftFf (g b : Tm) : Tm :=
  let A := gsa14Truth g (gskAnd (gskAlgT g) (ginFf g) b)
  gseLamA g A (gsa14Truth g (ginFf g)) (qS g A)
def gsa14AndLeft (g a b : Tm) : Tm :=
  Examples.TT.ifTm g (gsa14AndLeftM g b) (gsa14AndLeftT g b) (gsa14AndLeftFf g b) a

def gsa14Bool2Ctx : Ctx := [Con, TmS (v 0) (ginBo (v 0)), TmS (v 0) (ginBo (v 0))]

section
variable {g d s a b a' b' : Tm}

theorem gsa14Truth_typed (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14Truth g b) (Ty g) := ginT_id hg (ginT_bool hg) hb (ginT_true hg)

theorem gsa14Truth_cong (hg : GinT g Con) (e : GinE b b' (TmS g (ginBo g))) :
    GinE (gsa14Truth g b) (gsa14Truth g b') (Ty g) :=
  ginCongId hg (ginT_bool hg) e (.refl (ginT_true hg))

theorem gsa14Truth_sub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hb : GinT b (TmS d (ginBo d))) :
    GinE (tySub g d (gsa14Truth d b) s)
      (gsa14Truth g (gsa14SB g d s b)) (Ty g) := gslS_idSubBT hg hd hs hb

theorem gsa14And_sub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (gsa14SB g d s (gskAnd (gskAlgT d) a b))
      (gskAnd (gskAlgT g) (gsa14SB g d s a) (gsa14SB g d s b)) (TmS g (ginBo g)) :=
  (gslS_ifSub hg hd hs hb (ginT_false hd) ha).trans
    (gslCongIf hg (.refl (gslT_subB hg hd hs hb)) (gslS_falseSub hg hd hs)
      (.refl (gslT_subB hg hd hs ha)) (gslT_subB hg hd hs ha))

theorem gsa14AndLeftF_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14AndLeftF g a b) (Ty g) :=
  gseT_arr hg (gsa14Truth_typed hg (gskT_ifB hg ha hb (ginT_false hg)))
    (gsa14Truth_typed hg ha)

theorem gsa14AndLeftF_cong (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g)))
    (ea : GinE a a' (TmS g (ginBo g))) (eb : GinE b b' (TmS g (ginBo g))) :
    GinE (gsa14AndLeftF g a b) (gsa14AndLeftF g a' b') (Ty g) :=
  gseCongArr hg (gsa14Truth_cong hg (gslCongIf hg eb (.refl (ginT_false hg)) ea ha))
    (gsa14Truth_cong hg ea)

theorem gsa14AndLeftF_sub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (tySub g d (gsa14AndLeftF d a b) s)
      (gsa14AndLeftF g (gsa14SB g d s a) (gsa14SB g d s b)) (Ty g) :=
  (gseS_arrSub hg hd hs (gsa14Truth_typed hd (gskT_ifB hd ha hb (ginT_false hd)))
    (gsa14Truth_typed hd ha)).trans
    (gseCongArr hg ((gsa14Truth_sub hg hd hs (gskT_ifB hd ha hb (ginT_false hd))).trans
      (gsa14Truth_cong hg (gsa14And_sub hg hd hs ha hb))) (gsa14Truth_sub hg hd hs ha))

/-- The actual dependent case motive has the stated type at each Boolean input. -/
theorem gsa14AndLeftM_at (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinE (tySub g (Examples.TT.boolE g) (gsa14AndLeftM g b) (Examples.TT.sgB g a))
      (gsa14AndLeftF g a b) (Ty g) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hS := ginT_sg hg hB ha
  exact (gsa14AndLeftF_sub hg hE hS (ginT_qB hg) (gseT_wkB hg hB hb)).trans
    (gsa14AndLeftF_cong hg (gslT_subB hg hE hS (ginT_qB hg))
      (gseS_qB hg ha) (gseS_wkSgB hg hB hb ha))

/-- A genuine object function, uniformly for arbitrary open Boolean operands. -/
theorem gsa14AndLeft_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14AndLeft g a b) (TmS g (gsa14AndLeftF g a b)) := by
  have hB := ginT_bool hg
  have hT := ginT_true hg
  have hF := ginT_false hg
  have hA := gsa14Truth_typed hg (gskT_ifB hg hT hb hF)
  have hC := gsa14Truth_typed hg hT
  have hE := ginT_ext hg hA
  have hP := ginT_p hg hA
  have eC := (gsa14Truth_sub hE hg hP hT).trans (gsa14Truth_cong hE (gseTrueSub hE hg hP))
  have hct := gseT_lamA hg hA hC
    (ginConv hE (ginT_refl hE (ginT_bool hE) (ginT_true hE)) eC.symm)
  have hA0 := gsa14Truth_typed hg (gskT_ifB hg hF hb hF)
  have hC0 := gsa14Truth_typed hg hF
  have hE0 := ginT_ext hg hA0
  have hP0 := ginT_p hg hA0
  have eA0 := gsa14Truth_cong hg (gslS_ifFalse hg hb hF)
  have hcf := gseT_lamA hg hA0 hC0
    (ginConv hE0 (ginT_q hg hA0) (gseCongTySub hE0 hg hP0 eA0))
  have hM := gsa14AndLeftF_typed (ginT_ext hg hB) (ginT_qB hg) (gseT_wkB hg hB hb)
  exact ginConv hg (ginT_if hg hM
    (ginConv hg hct (gsa14AndLeftM_at hg hT hb).symm)
    (ginConv hg hcf (gsa14AndLeftM_at hg hF hb).symm) ha) (gsa14AndLeftM_at hg ha hb)

end
end Gat
end TreeCalculus
