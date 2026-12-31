/-
# The eager tree-net PCA equals the tree PCA

**`pk1Net`** has carrier `Tree` and application `netApp`: the existence of a
finishing compiled eager net run. Its K and S laws are transported through
soundness and adequacy. **`pk1Net_eq_tree`** proves equality with `pk1Tree`,
including the chosen K and S elements. **`pk1Net_equiv_tree`** and
**`pk1Net_equiv`** give applicative equivalence with trees and K1.
**`pk1NetGodel`** transports the existing internal tree Gödel numbering.

Not proved here. This identifies two presentations of strict tree application;
it does not put a PCA on all interaction nets or on graph-isomorphism classes.
No separate numbering of arbitrary nets is constructed.
-/
import TreeCalculus.AsmGenNetApp
import TreeCalculus.PcaK1Crit

namespace TreeCalculus.AsmGen.Net

/-- The PCA of trees applied by their compiled eager interaction nets. -/
def pk1Net : Pk1Pca where
  A := Tree
  app := netApp
  det := netApp_det
  k := Tree.kT
  s := Tree.sT
  k_ax := by
    intro a b
    obtain ⟨ka, h₁, h₂⟩ := pk1Tree.k_ax a b
    exact ⟨ka, (netApp_iff_eval _ _ _).mpr h₁, (netApp_iff_eval _ _ _).mpr h₂⟩
  s_ax := by
    intro a b
    obtain ⟨sa, sab, h₁, h₂, h₃⟩ := pk1Tree.s_ax a b
    refine ⟨sa, sab, (netApp_iff_eval _ _ _).mpr h₁,
      (netApp_iff_eval _ _ _).mpr h₂, ?_⟩
    intro c ac bc r hac hbc hr
    exact (netApp_iff_eval _ _ _).mpr (h₃ c ac bc r
      ((netApp_iff_eval _ _ _).mp hac) ((netApp_iff_eval _ _ _).mp hbc)
      ((netApp_iff_eval _ _ _).mp hr))

/-- Soundness and adequacy give equality of the two PCA structures. -/
theorem pk1Net_eq_tree : pk1Net = pk1Tree := by
  unfold pk1Net pk1Tree
  simp only [netApp_eq_eval]

/-- The equal presentations are applicatively equivalent. -/
theorem pk1Net_equiv_tree : Pk1Equiv pk1Net pk1Tree := by
  rw [pk1Net_eq_tree]
  exact pk1Equiv_refl pk1Tree

/-- Eager tree-net application is applicatively equivalent to Kleene's K1. -/
theorem pk1Net_equiv : Pk1Equiv pk1Net pk1K1 := by
  rw [pk1Net_eq_tree]
  exact pk1Tree_equiv

/-- The internal tree Gödel numbering, transported to net application. -/
noncomputable def pk1NetGodel : Pk1Godel pk1Net :=
  pk1Net_eq_tree.symm ▸ pk1TreeGodel

end TreeCalculus.AsmGen.Net
