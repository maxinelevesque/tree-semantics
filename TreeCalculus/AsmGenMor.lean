/-
# Applicative morphisms act on assemblies

An applicative morphism `γ : Pk1Mor P Q` sends an assembly to the same
carrier with realizers `∃ a, X.real x a ∧ γ.rel a b`. **`mapAlong`** proves
that every tracked function remains tracked, using `γ.realized` and bracket
abstraction; **`induced`** packages this action as a functor.

**`comparison`** turns a `Pk1Le` witness into a natural transformation
whose components are identity functions. **`identityIso`** and
**`compositionIso`** identify the action of identity and composite
applicative morphisms with the identity and composite functors.
**`equivalence_of_pca`** proves that `Pk1Equiv P Q` gives an equivalence of
assembly categories, including naturality of both directions of both
isomorphisms. Its tracking witnesses are exactly the four PCA comparisons.

Prior work: this is the assembly-level construction in the theory of
Longley applicative morphisms (the literature notes cite Longley's thesis,
1995, ECS-LFCS-95-332). No theorem number is asserted for this formulation.

Not proved here. General realizability toposes, geometric morphisms and
Longley's correspondence, pseudofunctor coherence equations, the PCA of
trees on nets, and reflection conjectures are outside this construction.
-/
import TreeCalculus.AsmGenCore

namespace TreeCalculus.AsmGen

noncomputable section

/-- Change realizers along an applicative morphism, keeping the carrier. -/
def along {P Q : Pk1Pca} (γ : Pk1Mor P Q) (X : Asm P) : Asm Q where
  carrier := X.carrier
  real := fun x b => ∃ a, X.real x a ∧ γ.rel a b
  inhab := by
    intro x
    obtain ⟨a, ha⟩ := X.inhab x
    obtain ⟨b, hb⟩ := γ.total a
    exact ⟨b, a, ha, hb⟩

/-- Transport a tracked function using the applicative morphism's realizer. -/
def mapAlong {P Q : Pk1Pca} (γ : Pk1Mor P Q) {X Y : Asm P}
    (f : Hom X Y) : Hom (along γ X) (along γ Y) :=
  ⟨f.fn, by
    obtain ⟨e, he⟩ := f.tracked
    obtain ⟨u, hu⟩ := γ.total e
    obtain ⟨r, hr⟩ := γ.realized
    let body : Pk1Tm Q.A (Option Empty) :=
      .app (.app (.const r) (.const u)) (.var none)
    obtain ⟨t, -, ht⟩ := pk1Lam_spec Q (fun e : Empty => e.elim) body
    refine ⟨t, ?_⟩
    rintro x b ⟨a, ha, hab⟩
    obtain ⟨c, hac, hc⟩ := he x a ha
    obtain ⟨ru, out, hru, hout, hrel⟩ := hr e a c u b hac hu hab
    exact ⟨out, ht b out (.app (.app (.const _) (.const _) hru) (.var none) hout),
      c, hc, hrel⟩⟩

/-- Transport along an applicative morphism preserves identity. -/
theorem mapAlong_id {P Q : Pk1Pca} (γ : Pk1Mor P Q) (X : Asm P) :
    mapAlong γ (id X) = id (along γ X) := Hom.ext rfl

/-- Transport along an applicative morphism preserves composition. -/
theorem mapAlong_comp {P Q : Pk1Pca} (γ : Pk1Mor P Q)
    {X Y Z : Asm P} (g : Hom Y Z) (f : Hom X Y) :
    mapAlong γ (comp g f) = comp (mapAlong γ g) (mapAlong γ f) := Hom.ext rfl

/-- The functor on assemblies induced by an applicative morphism. -/
def induced {P Q : Pk1Pca} (γ : Pk1Mor P Q) : Functor P Q where
  obj := along γ
  map := mapAlong γ
  map_id := mapAlong_id γ
  map_comp := mapAlong_comp γ

/-- A PCA relation comparison gives identity functions between image assemblies. -/
def comparison {P Q : Pk1Pca} {γ δ : Pk1Mor P Q}
    (h : Pk1Le Q γ.rel δ.rel) : NatTrans (induced γ) (induced δ) where
  app := fun X => ⟨fun x => x, by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    rintro x b ⟨a, ha, hab⟩
    obtain ⟨c, hbc, hac⟩ := ht a b hab
    exact ⟨c, hbc, a, ha, hac⟩⟩
  naturality := fun _ => Hom.ext rfl

/-- Comparisons in both directions give a natural isomorphism. -/
def comparisonIso {P Q : Pk1Pca} {γ δ : Pk1Mor P Q}
    (h : Pk1Le Q γ.rel δ.rel) (h' : Pk1Le Q δ.rel γ.rel) :
    NatIso (induced γ) (induced δ) where
  hom := comparison h
  inv := comparison h'
  inv_hom := fun _ => Hom.ext rfl
  hom_inv := fun _ => Hom.ext rfl

/-- The identity applicative morphism acts naturally as the identity functor. -/
def identityIso (P : Pk1Pca) :
    NatIso (induced (pk1MorId P)) (Functor.identity P) where
  hom := {
    app := fun X => ⟨fun x => x, P.iE, by
      rintro x b ⟨a, ha, hab⟩
      change a = b at hab
      exact ⟨b, P.iE_app b, hab ▸ ha⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv := {
    app := fun X => ⟨fun x => x, P.iE,
      fun _ a ha => ⟨a, P.iE_app a, a, ha, rfl⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv_hom := fun _ => Hom.ext rfl
  hom_inv := fun _ => Hom.ext rfl

/-- Relational composition acts as composite functors, up to reassociation
of the existential realizability witnesses. -/
def compositionIso {P Q R : Pk1Pca} (γ : Pk1Mor P Q) (δ : Pk1Mor Q R) :
    NatIso (induced (pk2MorComp γ δ)) (Functor.comp (induced γ) (induced δ)) where
  hom := {
    app := fun X => ⟨fun x => x, R.iE, by
      rintro x c ⟨a, ha, b, hab, hbc⟩
      exact ⟨c, R.iE_app c, b, ⟨a, ha, hab⟩, hbc⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv := {
    app := fun X => ⟨fun x => x, R.iE, by
      rintro x c ⟨b, ⟨a, ha, hab⟩, hbc⟩
      exact ⟨c, R.iE_app c, a, ha, b, hab, hbc⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv_hom := fun _ => Hom.ext rfl
  hom_inv := fun _ => Hom.ext rfl

/-- Comparisons between a relational round trip and equality give the
natural round-trip isomorphism directly. All component functions are identities. -/
def roundTripIso {P Q : Pk1Pca} (γ : Pk1Mor P Q) (δ : Pk1Mor Q P)
    (outward : Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel δ.rel))
    (inward : Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a')) :
    NatIso (Functor.identity P) (Functor.comp (induced γ) (induced δ)) where
  hom := {
    app := fun X => ⟨fun x => x, by
      obtain ⟨t, ht⟩ := outward
      refine ⟨t, fun x a ha => ?_⟩
      obtain ⟨c, hac, b, hab, hbc⟩ := ht a a rfl
      exact ⟨c, hac, b, ⟨a, ha, hab⟩, hbc⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv := {
    app := fun X => ⟨fun x => x, by
      obtain ⟨t, ht⟩ := inward
      refine ⟨t, ?_⟩
      rintro x c ⟨b, ⟨a, ha, hab⟩, hbc⟩
      obtain ⟨a', hca, haa⟩ := ht a c ⟨b, hab, hbc⟩
      exact ⟨a', hca, haa ▸ ha⟩⟩
    naturality := fun _ => Hom.ext rfl }
  inv_hom := fun _ => Hom.ext rfl
  hom_inv := fun _ => Hom.ext rfl

/-- Construct the assembly equivalence from the two applicative morphisms
and the four uniform comparison witnesses. -/
def equivalenceOfComparisons {P Q : Pk1Pca} (γ : Pk1Mor P Q) (δ : Pk1Mor Q P)
    (h₁ : Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel δ.rel))
    (h₂ : Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a'))
    (h₃ : Pk1Le Q (fun b b' => b = b') (pk1Comp δ.rel γ.rel))
    (h₄ : Pk1Le Q (pk1Comp δ.rel γ.rel) (fun b b' => b = b')) : Equivalence P Q where
  forward := induced γ
  backward := induced δ
  unit := roundTripIso γ δ h₁ h₂
  counit := (roundTripIso δ γ h₃ h₄).symm

/-- Applicatively equivalent PCAs have equivalent categories of assemblies.
The conclusion includes functors, naturality, and inverse component equations. -/
theorem equivalence_of_pca {P Q : Pk1Pca} (h : Pk1Equiv P Q) :
    Nonempty (Equivalence P Q) := by
  obtain ⟨γ, δ, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨equivalenceOfComparisons γ δ h₁ h₂ h₃ h₄⟩

end

end TreeCalculus.AsmGen
