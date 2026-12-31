/-
# Exact contextual copying for generic constructor regions

**`copy_local`** constructs a W1 run copying any linear constructor region
in exactly its constructor volume. It produces two disjoint regions of
the original value and an exact replacement of the input and duplicator.
The table need only be well-formed and contain the six entries checked by
`ResourceShape`. Both standard cell layouts are supported.

Not proved here. Resource copying does not evaluate a pending computation,
simulate an application, or establish whole-program strict soundness.
-/
import TreeCalculus.IxRegionCopyFork

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} {R : Resources C}

/-- Exact structural copying in any containing net, for either standard layout. -/
theorem copy_local {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T) (t : Tree) : CopyAt R T t := by
  induction t with
  | leaf =>
    intro N d ns q₀ q₁ hw hd hr _ _ hq₀ hq₁ hout
    exact copy_leaf_local hT hW N d ns q₀ q₁ hw hd hr hq₀ hq₁ hout
  | stem t ih => exact copy_stem_of hT hW ih
  | fork t u iht ihu => exact copy_fork_of hT hW iht ihu

end TreeCalculus.Ix.Region
