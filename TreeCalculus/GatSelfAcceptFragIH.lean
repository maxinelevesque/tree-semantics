/-
# Actual certificate IH at original numeric equation problems

Applying the universal internal IH first yields identities at the parsed
original judgement endpoints. Actual Cantor-projection identity proofs
then transport those endpoints to the requested input term codes.

* **`gsa14FragIHProblem`**: the internal certificate IH supplies an actual
  guarded action identity for any requested original coded equation and
  numeric certificate, at the same global syntax budget and any suffix.

Not proved here. The certificate induction step or the completed uniform
numeric fragment soundness term.
-/
import TreeCalculus.GatSelfAcceptFragSoundFam
import TreeCalculus.GatSelfAcceptFragPair
import TreeCalculus.GatSelfAcceptWordImpLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m a b d z h : Tm}

def gsa14FragIHProblem (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14FragSoundAll g n))) :
    gsa14NatImp g (gsa14FragValidI g n m (gsa14FragProblem (gskAlgT g) a b d))
      (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) :=
  gsa14NatImpEndpoints hg (gsa14FragSoundIH hg hn hm (gsa14FragProblem_typed hg ha hb hd) hz hh)
    (gsa14WordDecFirst hg hm hz (gsa14FragProblemLeft hg ha hb hd))
    (gsa14WordDecFirst hg hm hz (gsa14FragProblemRight hg ha hb hd))

end
end Gat
end TreeCalculus
