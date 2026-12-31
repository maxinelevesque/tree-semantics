/-
# The converse comparison for equivalences of assemblies over sets

**`pcaEquiv_of_setEquivalence`** extracts two applicative morphisms from
an assembly equivalence over sets and proves all four round-trip
comparisons. Product, subset-domain, codiscrete, and cover preservation
are derived from the equivalence itself. The reconstructed functors are
compared on the generic assemblies to obtain the PCA comparisons.
**`goi_tree_no_setEquivalence`** therefore separates GoI assemblies from
tree assemblies in this class; `goi_net_no_setEquivalence` does the same
for the operational eager tree-net PCA.

The exact excluded class is `SetEquivalence`: both functors retain
carriers and functions strictly, and both natural round-trip
isomorphisms have identity underlying functions. These data give an
ordinary `AsmGen.Equivalence` by `SetEquivalence.toEquivalence`.

Prior work. This is an assembly-level converse in Longley's theory
(Realizability Toposes and Language Semantics, thesis, 1995, chapter 2),
not a new correspondence theorem. Johnstone, Geometric morphisms of
realizability toposes (2013), extends the topos-level theory; his theorem
is cited as context and is not invoked by these proofs.

Not proved here. Arbitrary categorical equivalences without specified
over-Set data, or functors commuting with underlying sets only up to an
unformalized strictification, are not excluded by the stated interface.
Full realizability toposes and geometric morphisms are out of scope.
-/
import TreeCalculus.PcaGoiExtract
import TreeCalculus.PcaGoiCompare

namespace TreeCalculus.Goi

noncomputable section

/-- Identity-function comparisons of a functor round trip give both PCA
comparisons, by evaluating the reconstructed inverse on the image generic. -/
theorem roundTripComparisons {P Q : Pk1Pca} (F : SetFunctor P Q) (G : SetFunctor Q P)
    (hF : PreservesPresentations F) (hG : PreservesPresentations G)
    (outward : ∀ X, ∃ t, AsmGen.Tracks X (G.obj (F.obj X)) t (fun x => x))
    (inward : ∀ X, ∃ t, AsmGen.Tracks (G.obj (F.obj X)) X t (fun x => x)) :
    Pk1Le P (fun a a' => a = a')
      (pk1Comp (extractMor F hF).rel (extractMor G hG).rel) ∧
    Pk1Le P (pk1Comp (extractMor F hF).rel (extractMor G hG).rel)
      (fun a a' => a = a') := by
  let X := generic P
  let u : AsmGen.Hom X (G.obj (F.obj X)) := ⟨fun x => x, outward X⟩
  let v : AsmGen.Hom (G.obj (F.obj X)) X := ⟨fun x => x, inward X⟩
  constructor
  · obtain ⟨t, ht⟩ := (AsmGen.comp (reconstructionIn G hG (F.obj X)) u).tracked
    exact ⟨t, fun a b hab => ht a b hab⟩
  · obtain ⟨t, ht⟩ := (AsmGen.comp v (reconstructionOut G hG (F.obj X))).tracked
    exact ⟨t, fun a b hab => ht a b hab⟩

/-- An equivalence of assemblies strictly over sets induces applicative
equivalence of their PCAs. All preservation properties are proved, not assumed. -/
theorem pcaEquiv_of_setEquivalence {P Q : Pk1Pca} (E : SetEquivalence P Q) : Pk1Equiv P Q := by
  have hF := E.preservesForward
  have hG := E.preservesBackward
  obtain ⟨p, p'⟩ := roundTripComparisons E.forward E.backward hF hG E.unit.hom E.unit.inv
  obtain ⟨q, q'⟩ := roundTripComparisons E.backward E.forward hG hF E.counit.inv E.counit.hom
  exact ⟨extractMor E.forward hF, extractMor E.backward hG, p, p', q, q'⟩

/-- There is no equivalence of GoI and tree assemblies strictly over sets,
with identity-function round-trip isomorphisms. -/
theorem goi_tree_no_setEquivalence : ¬ Nonempty (SetEquivalence pk1Goi pk1Tree) :=
  fun ⟨E⟩ => pk1Goi_not_equiv_tree (pcaEquiv_of_setEquivalence E)

/-- The same assembly-level separation holds for operational eager tree nets. -/
theorem goi_net_no_setEquivalence : ¬ Nonempty (SetEquivalence pk1Goi AsmGen.Net.pk1Net) :=
  fun ⟨E⟩ => pk1Goi_not_equiv_net (pcaEquiv_of_setEquivalence E)

end

end TreeCalculus.Goi
