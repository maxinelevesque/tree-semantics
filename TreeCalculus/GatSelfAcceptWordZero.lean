/-
# The actual paired word decoder has identity action at zero fuel

The function's zero equation returns the numeric second projection. The
second Cantor-projection law is an internal identity proof, so composing
the two gives an actual identity proof for the paired decoder interface.

* **`gsa14WordDecZero`**: the paired zero decoder computes judgementally to
  the actual second numeric projection.
* **`gsa14WordDecZeroPf_typed`**: for arbitrary open original code and
  suffix, one explicit `J` proof establishes `Id ℕ (decode 0 code suffix)
  suffix`. No judgemental Cantor-projection equation is asserted.

Not proved here. Numeric fragment soundness or inversion of the syntax
recognizer on arbitrary numeric inputs.
-/
import TreeCalculus.GatSelfAcceptWordStableEq
import TreeCalculus.GatSelfAcceptWordTransport

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14WordDecZeroPf (g t z : Tm) : Tm :=
  gseTrnN g (gsa14WordDecI g (giZero g) t z) (gskRI g (gskPairI g t z)) z
    (giRefl g (giNatTy g) (gsa14WordDecI g (giZero g) t z)) (gsiUPSndBody g t z)

/-- The paired zero decoder's actual judgemental computation stops at the numeric projection. -/
theorem gsa14WordDecZero {g t z : Tm} (hg : GinT g Con)
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinE (gsa14WordDecI g (giZero g) t z) (gskRI g (gskPairI g t z)) (TmS g (giNatTy g)) :=
  gsa14WordFunZeroAp hg (gskT_pair hg ht hz)

/-- The original-code/suffix zero decoder is internally the identity action. -/
theorem gsa14WordDecZeroPf_typed {g t z : Tm} (hg : GinT g Con)
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordDecZeroPf g t z) (TmS g (gseIdN g (gsa14WordDecI g (giZero g) t z) z)) := by
  have hD := gsa14WordDec_typed hg (ginT_zero hg) ht hz
  have hR := gskT_R hg (gskT_pair hg ht hz)
  have e0 := gsa14WordDecZero hg ht hz
  exact (gsa14NatEqTrans hg (gsa14NatEqOf hg hD hR e0) (gsa14NatEqPairR hg ht hz)).typed

end Gat
end TreeCalculus
