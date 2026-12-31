/-
# Internal monotonicity for a shared Boolean guard

A conditional is used positively only when its guard is identical on both
sides. Its actual dependent Boolean eliminator chooses the supplied proof
function for the selected branch.

* **`gsa14MonoIf_typed`** constructs an actual internal truth-implication
  function for `if q a b` from functions for `a → c` and `b → d`.

Not proved here. Uniform internal checker monotonicity or internal fragment
soundness.
-/
import TreeCalculus.GatSelfAcceptBoolLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Boolean acceptance implication as an actual internal function type. -/
def gsa14MonoF (g a b : Tm) : Tm := gseArr g (gsa14Truth g a) (gsa14Truth g b)

def gsa14MonoIfM (g a b c d : Tm) : Tm :=
  let E := Examples.TT.boolE g
  gsa14MonoF E
    (gskIfB E (qS g (ginBo g)) (gseWkB g (ginBo g) a) (gseWkB g (ginBo g) b))
    (gskIfB E (qS g (ginBo g)) (gseWkB g (ginBo g) c) (gseWkB g (ginBo g) d))

def gsa14MonoIf (g q a b c d f h : Tm) : Tm :=
  Examples.TT.ifTm g (gsa14MonoIfM g a b c d) f h q

section
variable {g d s q a b c e a' b' f h : Tm}

theorem gsa14MonoF_typed (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14MonoF g a b) (Ty g) :=
  gseT_arr hg (gsa14Truth_typed hg ha) (gsa14Truth_typed hg hb)

theorem gsa14MonoF_cong (hg : GinT g Con)
    (ea : GinE a a' (TmS g (ginBo g))) (eb : GinE b b' (TmS g (ginBo g))) :
    GinE (gsa14MonoF g a b) (gsa14MonoF g a' b') (Ty g) :=
  gseCongArr hg (gsa14Truth_cong hg ea) (gsa14Truth_cong hg eb)

theorem gsa14MonoF_sub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (tySub g d (gsa14MonoF d a b) s)
      (gsa14MonoF g (gsa14SB g d s a) (gsa14SB g d s b)) (Ty g) :=
  (gseS_arrSub hg hd hs (gsa14Truth_typed hd ha) (gsa14Truth_typed hd hb)).trans
    (gseCongArr hg (gsa14Truth_sub hg hd hs ha) (gsa14Truth_sub hg hd hs hb))

/-- Substitution of the actual dependent-if guard and weakened branch values. -/
theorem gsa14IfWk_at (hg : GinT g Con)
    (hq : GinT q (TmS g (ginBo g))) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) :
    GinE (gsa14SB g (Examples.TT.boolE g) (Examples.TT.sgB g q)
      (gskIfB (Examples.TT.boolE g) (qS g (ginBo g))
        (gseWkB g (ginBo g) a) (gseWkB g (ginBo g) b)))
      (gskIfB g q a b) (TmS g (ginBo g)) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hq
  exact (gslS_ifSub hg hE hs (gseT_wkB hg hB ha) (gseT_wkB hg hB hb) (ginT_qB hg)).trans
    (gslCongIf hg (gseS_wkSgB hg hB ha hq) (gseS_wkSgB hg hB hb hq)
      (gseS_qB hg hq) (gslT_subB hg hE hs (ginT_qB hg)))

theorem gsa14MonoIfM_at (hg : GinT g Con)
    (hq : GinT q (TmS g (ginBo g))) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (hc : GinT c (TmS g (ginBo g)))
    (he : GinT e (TmS g (ginBo g))) :
    GinE (tySub g (Examples.TT.boolE g) (gsa14MonoIfM g a b c e) (Examples.TT.sgB g q))
      (gsa14MonoF g (gskIfB g q a b) (gskIfB g q c e)) (Ty g) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hq
  have h1 := gskT_ifB hE (ginT_qB hg) (gseT_wkB hg hB ha) (gseT_wkB hg hB hb)
  have h2 := gskT_ifB hE (ginT_qB hg) (gseT_wkB hg hB hc) (gseT_wkB hg hB he)
  exact (gsa14MonoF_sub hg hE hs h1 h2).trans
    (gsa14MonoF_cong hg (gsa14IfWk_at hg hq ha hb) (gsa14IfWk_at hg hq hc he))

/-- One actual function lifts two internal branch implications under a shared guard. -/
theorem gsa14MonoIf_typed (hg : GinT g Con)
    (hq : GinT q (TmS g (ginBo g))) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (hc : GinT c (TmS g (ginBo g)))
    (he : GinT e (TmS g (ginBo g)))
    (hf : GinT f (TmS g (gsa14MonoF g a c))) (hh : GinT h (TmS g (gsa14MonoF g b e))) :
    GinT (gsa14MonoIf g q a b c e f h)
      (TmS g (gsa14MonoF g (gskIfB g q a b) (gskIfB g q c e))) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hM := gsa14MonoF_typed hE
    (gskT_ifB hE (ginT_qB hg) (gseT_wkB hg hB ha) (gseT_wkB hg hB hb))
    (gskT_ifB hE (ginT_qB hg) (gseT_wkB hg hB hc) (gseT_wkB hg hB he))
  have eT := (gsa14MonoIfM_at hg (ginT_true hg) ha hb hc he).trans
    (gsa14MonoF_cong hg (gseS_ifTrueB hg ha hb) (gseS_ifTrueB hg hc he))
  have eF := (gsa14MonoIfM_at hg (ginT_false hg) ha hb hc he).trans
    (gsa14MonoF_cong hg (gslS_ifFalse hg ha hb) (gslS_ifFalse hg hc he))
  exact ginConv hg (ginT_if hg hM (ginConv hg hf eT.symm) (ginConv hg hh eF.symm) hq)
    (gsa14MonoIfM_at hg hq ha hb hc he)

end
end Gat
end TreeCalculus
