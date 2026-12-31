/-
# Assembly equivalences with specified natural bijections of underlying sets

**`OverSet`** equips an existing `AsmGen.Functor` with inverse carrier
maps, natural on every assembly morphism. **`OverSet.normalize`** turns
these data into a `SetFunctor`. **`OverSetEquivalence`** equips an existing
`AsmGen.Equivalence` with such bijections for both functors and requires
the unit and counit, in both directions, to commute with them.
**`overSetEquivalenceOfComparisons`** equips the committed assembly
equivalence induced by applicative comparisons with identity carrier
bijections. **`pk1Equiv_iff_overSetEquivalence`** proves that applicative
equivalence is equivalent to existence of these assembly equivalences.
**`tree_k1_overSetEquivalence`** supplies a nontrivial inhabited example.
**`goi_tree_no_overSetEquivalence`** excludes exactly this class between
GoI and trees.

Prior work. This is explicit change of carrier in the assembly-level
comparison of Longley (thesis, 1995, chapter 2). The iff is the
assembly-level form of that correspondence, formalized here using the
committed forward construction and our extraction proof. Johnstone
(Geometric morphisms of realizability toposes, 2013) is relevant to
the further topos comparison, not to the
carrier-transport argument proved here.

Not proved here. An arbitrary abstract assembly equivalence is not shown
to supply the specified underlying-set bijections. Full realizability
toposes, inverse-image functors, and geometric morphisms are out of scope.
-/
import TreeCalculus.PcaGoiAsmEquiv

namespace TreeCalculus.Goi

noncomputable section

/-- A natural isomorphism from the underlying carrier functor to itself
after applying F, written with both inverse carrier functions. -/
structure OverSet {P Q : Pk1Pca} (F : AsmGen.Functor P Q) where
  down : ∀ X, (F.obj X).carrier → X.carrier
  up : ∀ X, X.carrier → (F.obj X).carrier
  down_up : ∀ X x, down X (up X x) = x
  up_down : ∀ X x, up X (down X x) = x
  naturality : ∀ {X Y} (f : AsmGen.Hom X Y) x,
    down Y ((F.map f).fn x) = f.fn (down X x)

namespace OverSet

/-- An induced assembly functor retains carriers and functions strictly. -/
def induced {P Q : Pk1Pca} (γ : Pk1Mor P Q) : OverSet (AsmGen.induced γ) where
  down _ x := x
  up _ x := x
  down_up _ _ := rfl
  up_down _ _ := rfl
  naturality _ _ := rfl

/-- Realization transported across the given natural carrier bijections. -/
def normalize {P Q : Pk1Pca} {F : AsmGen.Functor P Q} (s : OverSet F) : SetFunctor P Q where
  real X x a := (F.obj X).real (s.up X x) a
  inhab X x := (F.obj X).inhab (s.up X x)
  mapTracked := by
    intro X Y f
    obtain ⟨t, ht⟩ := (F.map f).tracked
    refine ⟨t, fun x a ha => ?_⟩
    obtain ⟨b, hab, hb⟩ := ht (s.up X x) a ha
    have hn := s.naturality f (s.up X x)
    rw [s.down_up] at hn
    have eq : (F.map f).fn (s.up X x) = s.up Y (f.fn x) :=
      (s.up_down Y _).symm.trans (congrArg (s.up Y) hn)
    exact ⟨b, hab, eq ▸ hb⟩

/-- Return a normalized image to its original carrier, preserving realizers. -/
def toOriginal {P Q : Pk1Pca} {F : AsmGen.Functor P Q} (s : OverSet F) (X : AsmGen.Asm P) :
    AsmGen.Hom (s.normalize.obj X) (F.obj X) :=
  ⟨s.up X, Q.iE, fun _ a ha => ⟨a, Q.iE_app a, ha⟩⟩

/-- Rename an original image point by its base point. -/
def fromOriginal {P Q : Pk1Pca} {F : AsmGen.Functor P Q} (s : OverSet F) (X : AsmGen.Asm P) :
    AsmGen.Hom (F.obj X) (s.normalize.obj X) :=
  ⟨s.down X, Q.iE, by
    intro x a ha
    refine ⟨a, Q.iE_app a, ?_⟩
    change (F.obj X).real (s.up X (s.down X x)) a
    rw [s.up_down]
    exact ha⟩

end OverSet

/-- The precise compatibility of a round-trip isomorphism with carrier bijections. -/
structure RoundTripOverSet {P Q : Pk1Pca} {F : AsmGen.Functor P Q} {G : AsmGen.Functor Q P}
    (s : OverSet F) (t : OverSet G)
    (u : AsmGen.NatIso (AsmGen.Functor.identity P) (AsmGen.Functor.comp F G)) : Prop where
  hom : ∀ X x, s.down X (t.down (F.obj X) ((u.hom.app X).fn x)) = x
  inv : ∀ X x, (u.inv.app X).fn x = s.down X (t.down (F.obj X) x)

/-- Normalize an outward round-trip component and prove its function is identity. -/
def normalizedRoundOut {P Q : Pk1Pca} {F : AsmGen.Functor P Q} {G : AsmGen.Functor Q P}
    (s : OverSet F) (t : OverSet G)
    (u : AsmGen.NatIso (AsmGen.Functor.identity P) (AsmGen.Functor.comp F G))
    (h : RoundTripOverSet s t u) (X : AsmGen.Asm P) :
    AsmGen.Hom X (t.normalize.obj (s.normalize.obj X)) := by
  let f := AsmGen.comp (t.fromOriginal (s.normalize.obj X))
    (AsmGen.comp (G.map (s.fromOriginal X)) (u.hom.app X))
  have hf : f.fn = fun x => x := by
    funext x
    change t.down (s.normalize.obj X)
      ((G.map (s.fromOriginal X)).fn ((u.hom.app X).fn x)) = x
    exact (t.naturality (s.fromOriginal X) ((u.hom.app X).fn x)).trans (h.hom X x)
  exact ⟨fun x => x, hf ▸ f.tracked⟩

/-- Normalize the inward component, using naturality of the inverse carrier map. -/
def normalizedRoundIn {P Q : Pk1Pca} {F : AsmGen.Functor P Q} {G : AsmGen.Functor Q P}
    (s : OverSet F) (t : OverSet G)
    (u : AsmGen.NatIso (AsmGen.Functor.identity P) (AsmGen.Functor.comp F G))
    (h : RoundTripOverSet s t u) (X : AsmGen.Asm P) :
    AsmGen.Hom (t.normalize.obj (s.normalize.obj X)) X := by
  let f := AsmGen.comp (u.inv.app X)
    (AsmGen.comp (G.map (s.toOriginal X)) (t.toOriginal (s.normalize.obj X)))
  have hf : f.fn = fun x => x := by
    funext x
    change (u.inv.app X).fn
      ((G.map (s.toOriginal X)).fn (t.up (s.normalize.obj X) x)) = x
    have h₁ := h.inv X ((G.map (s.toOriginal X)).fn (t.up (s.normalize.obj X) x))
    have h₂ := congrArg (s.down X)
      (t.naturality (s.toOriginal X) (t.up (s.normalize.obj X) x))
    have h₃ := congrArg (fun y => s.down X (s.up X y)) (t.down_up (s.normalize.obj X) x)
    exact h₁.trans (h₂.trans (h₃.trans (s.down_up X x)))
  exact ⟨fun x => x, hf ▸ f.tracked⟩

/-- Round-trip compatibility survives normalization to strict carriers. -/
theorem normalizedRoundIso {P Q : Pk1Pca} {F : AsmGen.Functor P Q} {G : AsmGen.Functor Q P}
    (s : OverSet F) (t : OverSet G)
    (u : AsmGen.NatIso (AsmGen.Functor.identity P) (AsmGen.Functor.comp F G))
    (h : RoundTripOverSet s t u) :
    SetIso (SetFunctor.identity P) (s.normalize.comp t.normalize) :=
  ⟨fun X => (normalizedRoundOut s t u h X).tracked,
    fun X => (normalizedRoundIn s t u h X).tracked⟩

/-- An existing assembly equivalence, equipped with natural carrier
bijections and unit/counit compatibility over sets. -/
structure OverSetEquivalence (P Q : Pk1Pca) where
  equivalence : AsmGen.Equivalence P Q
  forward : OverSet equivalence.forward
  backward : OverSet equivalence.backward
  unit : RoundTripOverSet forward backward equivalence.unit
  counit : RoundTripOverSet backward forward equivalence.counit.symm

/-- Normalize both functors and their round trips to the strict interface. -/
def OverSetEquivalence.normalize {P Q : Pk1Pca} (E : OverSetEquivalence P Q) :
    SetEquivalence P Q where
  forward := E.forward.normalize
  backward := E.backward.normalize
  unit := normalizedRoundIso E.forward E.backward E.equivalence.unit E.unit
  counit := (normalizedRoundIso E.backward E.forward E.equivalence.counit.symm E.counit).symm

/-- The converse comparison also holds for specified natural carrier bijections. -/
theorem pcaEquiv_of_overSetEquivalence {P Q : Pk1Pca} (E : OverSetEquivalence P Q) :
    Pk1Equiv P Q := pcaEquiv_of_setEquivalence E.normalize

/-- The committed equivalence from PCA comparisons lies over Set: its
carrier bijections and both round-trip component functions are identities. -/
def overSetEquivalenceOfComparisons {P Q : Pk1Pca} (γ : Pk1Mor P Q) (δ : Pk1Mor Q P)
    (h₁ : Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel δ.rel))
    (h₂ : Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a'))
    (h₃ : Pk1Le Q (fun b b' => b = b') (pk1Comp δ.rel γ.rel))
    (h₄ : Pk1Le Q (pk1Comp δ.rel γ.rel) (fun b b' => b = b')) :
    OverSetEquivalence P Q where
  equivalence := AsmGen.equivalenceOfComparisons γ δ h₁ h₂ h₃ h₄
  forward := OverSet.induced γ
  backward := OverSet.induced δ
  unit := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  counit := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Applicative equivalence supplies compatible natural carrier bijections
on the equivalence of assembly categories. -/
theorem overSetEquivalence_of_pcaEquiv {P Q : Pk1Pca} (h : Pk1Equiv P Q) :
    Nonempty (OverSetEquivalence P Q) := by
  obtain ⟨γ, δ, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨overSetEquivalenceOfComparisons γ δ h₁ h₂ h₃ h₄⟩

/-- The assembly-level correspondence for equivalences with specified
compatible natural bijections of underlying sets. -/
theorem pk1Equiv_iff_overSetEquivalence (P Q : Pk1Pca) :
    Pk1Equiv P Q ↔ Nonempty (OverSetEquivalence P Q) :=
  ⟨overSetEquivalence_of_pcaEquiv, fun ⟨E⟩ => pcaEquiv_of_overSetEquivalence E⟩

/-- Trees and K1 give an inhabited over-Set equivalence between the
assembly categories of two nontrivial PCAs. -/
theorem tree_k1_overSetEquivalence : Nonempty (OverSetEquivalence pk1Tree pk1K1) :=
  overSetEquivalence_of_pcaEquiv pk1Tree_equiv

/-- No GoI/tree assembly equivalence has these compatible underlying-set bijections. -/
theorem goi_tree_no_overSetEquivalence : ¬ Nonempty (OverSetEquivalence pk1Goi pk1Tree) :=
  fun ⟨E⟩ => pk1Goi_not_equiv_tree (pcaEquiv_of_overSetEquivalence E)

/-- The non-strict over-Set comparison also excludes the operational net PCA. -/
theorem goi_net_no_overSetEquivalence :
    ¬ Nonempty (OverSetEquivalence pk1Goi AsmGen.Net.pk1Net) :=
  fun ⟨E⟩ => pk1Goi_not_equiv_net (pcaEquiv_of_overSetEquivalence E)

end

end TreeCalculus.Goi
