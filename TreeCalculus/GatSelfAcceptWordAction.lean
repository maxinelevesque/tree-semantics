/-
# Actual fixed-budget local monoid actions from syntactic proofs

Both recursor proofs are applied to actual internal guard proofs. The unit
law needs only its literal syntax view; multiplication also uses recognition
at the chosen global budget.

* **`gsa14WordUnitAction`**, **`gsa14WordBinaryAction`**: actual local action
  identities at any open global budget, original code and suffix.

Not proved here. Uniform numeric fragment certificate soundness or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordUnit
import TreeCalculus.GatSelfAcceptWordBinaryInd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g a b m t z : Tm}

def gsa14BoolAndProof (hg : GinT g Con) (p : gsa14BoolProof g a) (q : gsa14BoolProof g b) :
    gsa14BoolProof g (gskAnd (gskAlgT g) a b) := by
  have hA := gsa14Truth_typed hg p.guard
  have hB := gsa14Truth_typed hg q.guard
  have hC := gsa14Truth_typed hg (gskT_ifB hg p.guard q.guard (ginT_false hg))
  have h1 := gseT_aplA hg hA (gseT_arr hg hB hC) (gsa14AndIntro_typed hg p.guard q.guard) p.typed
  exact ⟨gskT_ifB hg p.guard q.guard (ginT_false hg),
    gseAplA g (gsa14Truth g b) (gsa14Truth g (gskAnd (gskAlgT g) a b))
      (gseAplA g (gsa14Truth g a) (gseArr g (gsa14Truth g b) (gsa14Truth g (gskAnd (gskAlgT g) a b)))
        (gsa14AndIntro g a b) p.term) q.term,
    gseT_aplA hg hB hC h1 q.typed⟩

def gsa14WordUnitAction (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14FragUnit (gskAlgT g) t)) :
    gsa14NatEq g (gsa14WordDecI g m t z) z :=
  gsa14NatImpApply hg (gsa14WordUnitOriginal hg hm ht hz) p.typed

def gsa14WordBinaryAction (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14MonTOKI g m t))
    (v : gsa14BoolProof g (gsa14FragBinary (gskAlgT g) t)) :
    gsa14NatEq g (gsa14WordDecI g m t z) (gsa14WordBinAct g m t z) :=
  gsa14NatImpApply hg (gsa14WordBinaryOriginal hg hm ht hz) (gsa14BoolAndProof hg p v).typed

end
end Gat
end TreeCalculus
