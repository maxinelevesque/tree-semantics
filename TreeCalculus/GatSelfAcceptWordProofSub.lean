/-
# Actual reindexing of internal syntactic truth proofs

Truth transport follows the actual Boolean substitution and recognizer
substitution equations. The resulting records keep their object terms.

* **`gsa14BoolProofSub`**, **`gsa14MonProofSub`**: actual proof reindexing
  for arbitrary Boolean guards and the original numeric term grammar.

Not proved here. Uniform numeric fragment certificate soundness or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordSelect

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s p m a : Tm}

def gsa14BoolProofSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (w : gsa14BoolProof d p) : gsa14BoolProof g (gsa14SB g d s p) :=
  ⟨gslT_subB hg hd hs w.guard, tmSub g d (gsa14Truth d p) w.term s,
    ginConv hg (ginT_tmSub hg hd (gsa14Truth_typed hd w.guard) w.typed hs)
      (gsa14Truth_sub hg hd hs w.guard)⟩

def gsa14MonProofSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (p : gsa14BoolProof d (gsa14MonTOKI d m a)) :
    gsa14BoolProof g (gsa14MonTOKI g (gsa14SN g d s m) (gsa14SN g d s a)) :=
  gsa14BoolProofConvert hg (gsa14BoolProofSub hg hd hs p)
    (gsa14MonTOK_typed hg (gslT_subN hg hd hs hm) (gslT_subN hg hd hs ha))
    (gsa14MonTOKSub hg hd hs hm ha (.refl (gslT_subN hg hd hs hm)) (.refl (gslT_subN hg hd hs ha)))

end
end Gat
end TreeCalculus
