/-
# The eager tree regions as an instance of generic regions

**`treeShape_iff`** and **`treeRegion_iff`** identify the generic shape and
linear-region predicates with F2's predicates in both directions, without
changing names, supports or wires. **`tree_resource_shape`** checks F2's
actual six resource entries. **`tree_copy_instance`** and
**`tree_erase_instance`** derive F2's full contextual resource contracts
from the generic proofs, including exact lengths and local replacements.

Not proved here. This comparison concerns constructor regions and resource
rules. It neither changes F2's eager evaluation theorem nor generalizes
its application semantics to arbitrary signatures.
-/
import TreeCalculus.IxRegionCopy
import TreeCalculus.IxRegionErase

namespace TreeCalculus.Ix.Region

/-- F2's L/S/F constructor selection. -/
def treeConstructors : Constructors TC.treeSig :=
  ⟨.L, .S, .F, rfl, rfl, rfl⟩

/-- F2's D/E resources have the standard arities and distinct kinds. -/
def treeResources : Resources treeConstructors where
  dup := .D
  erase := .E
  arity_dup := rfl
  arity_erase := rfl
  dup_leaf := by intro h; cases h
  dup_stem := by intro h; cases h
  dup_fork := by intro h; cases h
  erase_leaf := by intro h; cases h
  erase_stem := by intro h; cases h
  erase_fork := by intro h; cases h

/-- The eager table uses constructor-first copying and boundary-first erasure. -/
theorem tree_resource_shape : ResourceShape TC.eagerTable treeResources false := by decide

/-- Generic shapes and F2's shapes are equivalent on the same net and support. -/
theorem treeShape_iff {N : Net TC.treeSig} {q : Port} {t : Tree} {ns : List Name} :
    RegionShape treeConstructors N q t ns ↔ TC.RegionShape N q t ns := by
  constructor
  · intro h
    induction h with
    | leaf hw hk => exact .leaf hw hk
    | stem hw hk ht ih => exact .stem hw hk ih
    | fork hw hk ht hu iht ihu => exact .fork hw hk iht ihu
  · intro h
    induction h with
    | leaf hw hk => exact .leaf hw hk
    | stem hw hk ht ih => exact .stem hw hk ih
    | fork hw hk ht hu iht ihu => exact .fork hw hk iht ihu

/-- The full linear-region predicates agree, including external ownership. -/
theorem treeRegion_iff {N : Net TC.treeSig} {q : Port} {t : Tree} {ns : List Name} :
    Region treeConstructors N q t ns ↔ TC.Region N q t ns := by
  constructor
  · intro h
    exact ⟨treeShape_iff.mp h.shape, h.distinct, h.external⟩
  · intro h
    exact ⟨treeShape_iff.mpr h.shape, h.distinct, h.external⟩

/-- Exact local replacement has the same meaning in the old and generic APIs. -/
theorem treeChange_iff {N G : Net TC.treeSig} {bs as : List Name} :
    LocalChange N G bs as ↔ TC.LocalChange N G bs as := by
  constructor
  · intro h
    exact ⟨h.removed, h.present, h.fresh, h.agents, h.wires, h.interface, h.loops⟩
  · exact Lazy.LocalChange.of_eager

/-- F2's full contextual copy contract follows from the generic copying theorem. -/
theorem tree_copy_instance : TC.CopySoundness := by
  intro N d t ns q₀ q₁ hw hd hr hn hne hq₀ hq₁ hout
  obtain ⟨G, ns₀, ns₁, hs, hr₀, hr₁, hd', hc⟩ :=
    copy_local tree_resource_shape TC.eagerTable_wellFormed t N d ns q₀ q₁
      hw hd (treeRegion_iff.mpr hr) hn hne hq₀ hq₁ hout
  exact ⟨G, ns₀, ns₁, hs, treeRegion_iff.mp hr₀, treeRegion_iff.mp hr₁,
    hd', treeChange_iff.mp hc⟩

/-- F2's full contextual erase contract follows from generic erasure. -/
theorem tree_erase_instance : TC.EraseSoundness := by
  intro N e t ns hw he hr hn
  obtain ⟨G, hs, hc⟩ := erase_local tree_resource_shape TC.eagerTable_wellFormed
    N e t ns hw he (treeRegion_iff.mpr hr) hn
  exact ⟨G, hs, treeChange_iff.mp hc⟩

end TreeCalculus.Ix.Region
