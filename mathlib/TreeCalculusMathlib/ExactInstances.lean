import TreeCalculusMathlib.Exactness
import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# The topos is regular and exact, as Mathlib instances

`TreeCalculusMathlib.Exactness` proves the fields of Mathlib's classes
`CategoryTheory.Regular` and `IsUniversallyEffectiveEquivalenceRelationCategory`
for the topos `RObj`. This module declares the instances themselves.

* `RObj.regular`                 **`Regular RObj`**: finite limits, coequalizers of kernel
                                 pairs, regular epimorphisms stable under base change
* `RObj.universallyExact`        **`IsUniversallyEffectiveEquivalenceRelationCategory RObj`**:
                                 every equivalence relation is effective, and its quotient map
                                 is a universal effective epimorphism

Together with enough projectives (`RObj.projectivePresentation`) and the closure
of the projectives under finite limits (`RObj.projective_closed`), these are the
hypotheses of the characterization of ex/lex completions by Carboni and Vitale;
that theorem, and the universal property of the completion, are not formalized,
because Mathlib has no exact completion.
-/

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Tree.RObj

/-- **The topos is a regular category**, as a Mathlib instance. -/
instance regular : Regular RObj where
  hasCoequalizer_of_isKernelPair h := hasCoequalizer_of_isKernelPair h
  regularEpiIsStableUnderBaseChange :=
    ⟨fun sq hg => by
      have : IsRegularEpi _ := hg
      exact isRegularEpi_of_isPullback sq⟩

/-- **Every equivalence relation in the topos is universally effective**, as a
Mathlib instance: the topos is exact. (Mathlib's class takes the two objects of
the relation as parameters, so the instance is stated for every pair.) -/
instance universallyExact (R A : RObj) :
    IsUniversallyEffectiveEquivalenceRelationCategory RObj (R := R) (A := A) where
  isUniversallyEffectiveEquivalenceRelation p₁ p₂ h := by
    obtain ⟨e⟩ := h.nonempty_equivalenceRelation
    obtain ⟨B, π, w, hpb, hpo, _, huniv⟩ := equivalenceRelation_effective p₁ p₂
      (fun _ g k h1 h2 => e.right_cancellation g k h1 h2)
      e.r e.reflexivity₁ e.reflexivity₂ e.s e.symmetry₁ e.symmetry₂
      e.c e.isLimit e.t e.transitivity₁ e.transitivity₂
    let ee : EffectiveEquivalenceRelation p₁ p₂ :=
      { toEquivalenceRelation := e, B := B, π := π, isKernelPair := hpb, isPushout := hpo }
    exact ⟨⟨⟨ee, fun _ _ i₁ i₂ g sq => huniv i₁ i₂ g sq⟩⟩⟩

end TreeCalculus.Tree.RObj
