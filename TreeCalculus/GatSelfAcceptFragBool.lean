/-
# Actual truth rules for the restricted syntax guards

Malformed-list tests occur negatively, while recursive term recognitions
occur positively. The constructors below extract actual recursive truth
proofs without assuming the code-only guards themselves are monotone.

* **`gsa14NandRight_typed`**: an actual dependent Boolean case term proves
  truth of `b` from truth of `if a then false else b`.
* **`gsa14FragAndProofL`**, **`gsa14FragAndProofR`**: actual conjunction
  proof extraction for the recursive term-recognition leaves.

Not proved here. Numeric fragment soundness or arbitrary-code grammar
inversion.
-/
import TreeCalculus.GatSelfAcceptFragLogic
import TreeCalculus.GatSelfAcceptMonoBase

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14NandRightF (g a b : Tm) : Tm := gsa14MonoF g (gskNand (gskAlgT g) a b) b
def gsa14NandRight (g a b : Tm) : Tm :=
  Examples.TT.ifTm g
    (gsa14NandRightF (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) b))
    (gsa14MonoFalse g b)
    (gseLamA g (gsa14Truth g b) (gsa14Truth g b) (qS g (gsa14Truth g b))) a

section
variable {g d s a b a' b' : Tm}

theorem gsa14NandSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (gsa14SB g d s (gskNand (gskAlgT d) a b))
      (gskNand (gskAlgT g) (gsa14SB g d s a) (gsa14SB g d s b)) (TmS g (ginBo g)) :=
  (gslS_ifSub hg hd hs (ginT_false hd) hb ha).trans
    (gslCongIf hg (gslS_falseSub hg hd hs) (.refl (gslT_subB hg hd hs hb))
      (.refl (gslT_subB hg hd hs ha)) (gslT_subB hg hd hs ha))

theorem gsa14NandRight_fam : gsa14BFam2 gsa14NandRightF where
  ty := fun hg ha hb => gsa14MonoF_typed hg (gskT_ifB hg ha (ginT_false hg) hb) hb
  sub := fun hg hd hs ha hb =>
    (gsa14MonoF_sub hg hd hs (gskT_ifB hd ha (ginT_false hd) hb) hb).trans
      (gsa14MonoF_cong hg (gsa14NandSub hg hd hs ha hb) (.refl (gslT_subB hg hd hs hb)))
  cong := fun hg ha ea eb => gsa14MonoF_cong hg
    (gslCongIf hg (.refl (ginT_false hg)) eb ea ha) eb

/-- Negative code-only guards can be discarded by an actual proof function. -/
theorem gsa14NandRight_typed (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14NandRight g a b) (TmS g (gsa14NandRightF g a b)) := by
  have eT := gsa14MonoF_cong hg (gseS_ifTrueB hg (ginT_false hg) hb) (.refl hb)
  have eF := gsa14MonoF_cong hg (gslS_ifFalse hg (ginT_false hg) hb) (.refl hb)
  exact gsa14BCase2_typed gsa14NandRight_fam hg ha hb
    (ginConv hg (gsa14MonoFalse_typed hg hb) eT.symm)
    (ginConv hg (gsa14MonoSame hg hb).typed eF.symm)

def gsa14FragNandProofR (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (p : gsa14BoolProof g (gskNand (gskAlgT g) a b)) :
    gsa14BoolProof g b :=
  ⟨hb, gseAplA g (gsa14Truth g (gskNand (gskAlgT g) a b)) (gsa14Truth g b) (gsa14NandRight g a b) p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard) (gsa14Truth_typed hg hb) (gsa14NandRight_typed hg ha hb) p.typed⟩

def gsa14FragAndProofL (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (p : gsa14BoolProof g (gskAnd (gskAlgT g) a b)) :
    gsa14BoolProof g a :=
  ⟨ha, gseAplA g (gsa14Truth g (gskAnd (gskAlgT g) a b)) (gsa14Truth g a) (gsa14AndLeft g a b) p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard) (gsa14Truth_typed hg ha) (gsa14AndLeft_typed hg ha hb) p.typed⟩

def gsa14FragAndProofR (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (p : gsa14BoolProof g (gskAnd (gskAlgT g) a b)) :
    gsa14BoolProof g b :=
  ⟨hb, gseAplA g (gsa14Truth g (gskAnd (gskAlgT g) a b)) (gsa14Truth g b) (gsa14AndRight g a b) p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard) (gsa14Truth_typed hg hb) (gsa14AndRight_typed hg ha hb) p.typed⟩

end
end Gat
end TreeCalculus
