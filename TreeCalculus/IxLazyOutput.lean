/-
# Garbage-free values over the lazy signature

**`Output N v`** says that exactly one constructor region at free zero
accounts for every agent, with zero scalar loops. `RegionShape.readback`
recovers a tree value in an arbitrary lazy context. **`output_normal`** and
**`output_readback`** make these certificates usable with W1's run theorems.
`output_of_eager` transports the existing eager no-garbage certificates.

Not proved here. A root constructor alone is not an `Output` certificate:
suspended children, other agents, and loops must all be excluded. These
lemmas do not show that any given suspended program reaches such a result.
-/
import TreeCalculus.IxLazyRegion

namespace TreeCalculus.Ix.Lazy

/-- Constructor-only regions read back as values even in a larger lazy net. -/
theorem RegionShape.readback {N : Net lazySig} {q : Port} {v : Tree} {ns : List Name}
    (h : RegionShape N q (Syntax.ofTree v) ns) (fuel : Nat) (hf : TC.treeDepth v < fuel) :
    readback N fuel q = some v := by
  induction v generalizing q ns fuel with
  | leaf =>
    cases h with
    | leaf hw hk =>
      cases fuel with
      | zero => simp [TC.treeDepth] at hf
      | succ fuel => simp [Lazy.readback, hw, hk]
  | stem t ih =>
    cases h with
    | stem hw hk ht =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hd : TC.treeDepth t < fuel := by simp only [TC.treeDepth] at hf; omega
        simp [Lazy.readback, hw, hk, ih ht fuel hd]
  | fork f x iht ihu =>
    cases h with
    | binary hw hk ht hu =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hdf : TC.treeDepth f < fuel := by simp only [TC.treeDepth] at hf; omega
        have hdx : TC.treeDepth x < fuel := by simp only [TC.treeDepth] at hf; omega
        simp [Lazy.readback, hw, hk, binaryKind, iht ht fuel hdf, ihu hu fuel hdx]

/-- No agents outside the returned value, and no scalar loop garbage. -/
def Output (N : Net lazySig) (v : Tree) : Prop :=
  ∃ ns, Region N (.free 0) (Syntax.ofTree v) ns ∧
    (∀ a, (N.agents a).isSome ↔ a ∈ ns) ∧ N.loops = 0

/-- An eager no-garbage output embeds as a lazy-signature no-garbage output. -/
theorem output_of_eager {N : Net TC.treeSig} {v : Tree} (h : TC.Output N v) :
    Output (eagerEmbedding.toMorphism.net N) v := by
  obtain ⟨ns, hr, hs, hl⟩ := h
  refine ⟨ns, ⟨RegionShape.of_eager hr.shape, hr.distinct, hr.external⟩, ?_, hl⟩
  intro a
  simpa [Polar.Morphism.net] using hs a

/-- Every runtime rule has a sink at its left principal. -/
theorem lazyTable_left_sink {r : Rule lazySig} (hr : r ∈ lazyTable) :
    lazyPolarity.principal r.left = false := by
  have h : ∀ r ∈ lazyTable, lazyPolarity.principal r.left = false := by decide
  exact h r hr

/-- A net with producer principals only has no lazy-table interaction. -/
theorem normal_of_sources {N : Net lazySig}
    (hp : ∀ a k, N.agents a = some k → lazyPolarity.principal k = true) :
    Normal lazyTable N := by
  intro M hs
  cases hs with
  | fire hr ha hb hw ho =>
    have hc := lazyTable_left_sink hr
    have hh := hp _ _ ha
    rw [hc] at hh
    cases hh

/-- Exact output support excludes every rule's consumer, hence every redex. -/
theorem output_normal {N : Net lazySig} {v : Tree} (h : Output N v) :
    Normal lazyTable N := by
  obtain ⟨ns, hr, hs, _⟩ := h
  apply normal_of_sources
  intro a k ha
  obtain ⟨j, hj, hp⟩ := hr.shape.producers a ((hs a).mp (by rw [ha]; rfl))
  have he : k = j := Option.some.inj (ha.symm.trans hj)
  simpa only [he] using hp

/-- A certified output has correct actual value readback. -/
theorem output_readback {N : Net lazySig} {v : Tree} (h : Output N v)
    (fuel : Nat) (hf : TC.treeDepth v < fuel) : readback N fuel (.free 0) = some v := by
  obtain ⟨ns, hr, _, _⟩ := h
  exact hr.shape.readback fuel hf

end TreeCalculus.Ix.Lazy
