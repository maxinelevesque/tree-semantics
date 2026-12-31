/-
# Copying arbitrary constructor regions

**`copy_local`** proves `CopySoundness`: copying any linear constructor
region yields two disjoint regions of the same tree in exactly its node count.
The proof uses structural induction, and the result includes exact support
replacement, framing, freshness, and unchanged interface and scalar loops.

Not proved here. Application simulation, including the S rule's three
recursive applications, is a separate obligation. Copying alone establishes
no termination claim for general nets.
-/
import TreeCalculus.IxTreeCopyFork
import TreeCalculus.IxTreeCopy

namespace TreeCalculus.Ix.TC

/-- The local copy contract holds for every constructor tree. -/
theorem copy_at (t : Tree) : CopyAt t := by
  induction t with
  | leaf =>
    intro N d ns q₀ q₁ hw hd hr _ _ hq₀ hq₁ hout
    exact copy_leaf_local N d ns q₀ q₁ hw hd hr hq₀ hq₁ hout
  | stem t ih => exact copy_stem_of ih
  | fork t u iht ihu => exact copy_fork_of iht ihu

/-- General context-local duplication with exactly one interaction per node. -/
theorem copy_local : CopySoundness := by
  intro N d t ns q₀ q₁
  exact copy_at t N d ns q₀ q₁

end TreeCalculus.Ix.TC
