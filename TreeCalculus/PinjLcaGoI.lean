/-
# A GoI situation with natural numbers as reflexive object

**`GoISituation`** specializes Abramsky--Haghverdi--Scott (2002),
Definition 4.1, to the fixed traced symmetric monoidal category
`Monoidal.partialInjections` and the fixed countable-copy functor `bang`.
Its fields require full functor coherence, all four monoidal natural
retraction pairs, and the three object retractions. **`natGoI`** fills
every field, giving the PInj example of AHS02 Proposition 5.2, also
Haghverdi--Scott (2006), Definition 2 and Example 8.

The category has all small types as objects and partial injections as
arrows, tensor is sum, unit is `Empty`, and trace is finite-path execution.
`Nat` is its reflexive object; it is not the category's only object.

Not proved here. AHS02 Proposition 4.2 additionally constructs a weak
linear category via Int and proves eight combinator equations. Neither
that categorical construction nor a full LCA or induced PCA is claimed
here. The following modules use its explicit application formula and
prove only the equations named there.
-/
import TreeCalculus.PinjLcaRetractions

namespace TreeCalculus.Pinj.Lca

/-- AHS02 Definition 4.1, specialized to the already proved category
`Monoidal.partialInjections` and countable-copy functor. All operations of
that fixed category and functor are fixed in the field types. -/
structure GoISituation (U : Type) where
  functor_coherence : BangStrongTraced
  exponentials : ExponentialRetractions
  reflexive : ReflexiveData U (bangObj U)

/-- The concrete GoI situation on partial injections, with reflexive `Nat`. -/
def natGoI : GoISituation Nat where
  functor_coherence := bangStrongTraced
  exponentials := exponentialRetractions
  reflexive := natReflexive

end TreeCalculus.Pinj.Lca
