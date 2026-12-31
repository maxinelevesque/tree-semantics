/-
# Fixed-type substitution notation for object checker computation

The natural and Boolean substitutions below retain their explicit CwF
annotations. They introduce no equation or new rule of `giPres`.

Not proved here. Any computation or checker acceptance result.
-/
import TreeCalculus.GatSelfEqPair

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Substitution at the fixed natural and Boolean types. -/
def gsa14SN (g d s t : Tm) : Tm := tmSub g d (giNatTy d) t s
def gsa14SB (g d s t : Tm) : Tm := tmSub g d (ginBo d) t s

end Gat
end TreeCalculus
