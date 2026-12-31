/-
# Assembly functors strictly over their underlying sets

**`SetFunctor`** gives a functor by changing only realization predicates;
objects keep their carriers and morphisms keep their functions.
**`SetEquivalence`** requires both round-trip isomorphisms to have identity
underlying functions. `toEquivalence` returns the existing `AsmGen`
categorical interface, including naturality and the inverse equations.

**`PreservesPresentations`** records preservation of binary products,
subset restrictions, codiscrete assemblies, and uniform covers in the
directions used for reconstruction. **`preservesForward`** proves that
every `SetEquivalence` supplies this data. The proof of cover preservation
uses explicit descent and an image assembly, not an assumption that a
surjection is a cover.

Prior work. This is a concrete part of Longley's regular-functor
comparison (thesis, 1995, chapter 2). See also Faber--van Oosten, More on
geometric morphisms between realizability toposes (2014), Theorem 1.6,
https://www.tac.mta.ca/tac/volumes/29/30/29-30.pdf. Johnstone's 2013
extension to geometric morphisms is not used here.

Not proved here. Arbitrary functors equipped only with natural bijections
of underlying sets are not strictified. The excluded equivalence class
below is stated using this strict carrier-preserving interface. No
general regular-category or full realizability-topos theorem is claimed.
-/
import TreeCalculus.PcaGoiAssembly

namespace TreeCalculus.Goi

noncomputable section

/-- A concrete assembly functor which keeps carriers and functions exactly. -/
structure SetFunctor (P Q : Pk1Pca) where
  real : (X : AsmGen.Asm P) → X.carrier → Q.A → Prop
  inhab : ∀ X x, ∃ a, real X x a
  mapTracked : ∀ {X Y : AsmGen.Asm P} (f : AsmGen.Hom X Y),
    ∃ e, ∀ x a, real X x a → ∃ b, Q.app e a b ∧ real Y (f.fn x) b

namespace SetFunctor

/-- The carrier is definitionally the original carrier. -/
def obj {P Q : Pk1Pca} (F : SetFunctor P Q) (X : AsmGen.Asm P) : AsmGen.Asm Q :=
  ⟨X.carrier, F.real X, F.inhab X⟩

/-- The mapped function is definitionally the original function. -/
def map {P Q : Pk1Pca} (F : SetFunctor P Q) {X Y : AsmGen.Asm P}
    (f : AsmGen.Hom X Y) : AsmGen.Hom (F.obj X) (F.obj Y) :=
  ⟨f.fn, F.mapTracked f⟩

/-- Identity and composition laws follow from equality of functions. -/
def toFunctor {P Q : Pk1Pca} (F : SetFunctor P Q) : AsmGen.Functor P Q where
  obj := F.obj
  map := F.map
  map_id _ := AsmGen.Hom.ext rfl
  map_comp _ _ := AsmGen.Hom.ext rfl

/-- The strict identity functor. -/
def identity (P : Pk1Pca) : SetFunctor P P where
  real X := X.real
  inhab X := X.inhab
  mapTracked f := f.tracked

/-- Composition in execution order. -/
def comp {P Q R : Pk1Pca} (F : SetFunctor P Q) (G : SetFunctor Q R) : SetFunctor P R where
  real X := G.real (F.obj X)
  inhab X := G.inhab (F.obj X)
  mapTracked f := (G.map (F.map f)).tracked

end SetFunctor

/-- An isomorphism of these functors whose component functions are identities. -/
structure SetIso {P Q : Pk1Pca} (F G : SetFunctor P Q) : Prop where
  hom : ∀ X, ∃ t, AsmGen.Tracks (F.obj X) (G.obj X) t (fun x => x)
  inv : ∀ X, ∃ t, AsmGen.Tracks (G.obj X) (F.obj X) t (fun x => x)

/-- Reverse a strict isomorphism over sets. -/
theorem SetIso.symm {P Q : Pk1Pca} {F G : SetFunctor P Q} (h : SetIso F G) : SetIso G F :=
  ⟨h.inv, h.hom⟩

/-- Identity component functions make both naturality squares commute. -/
def SetIso.toNatIso {P Q : Pk1Pca} {F G : SetFunctor P Q} (h : SetIso F G) :
    AsmGen.NatIso F.toFunctor G.toFunctor where
  hom := { app X := ⟨fun x => x, h.hom X⟩
           naturality _ := AsmGen.Hom.ext rfl }
  inv := { app X := ⟨fun x => x, h.inv X⟩
           naturality _ := AsmGen.Hom.ext rfl }
  inv_hom _ := AsmGen.Hom.ext rfl
  hom_inv _ := AsmGen.Hom.ext rfl

/-- Equivalence over sets, with strict carriers and identity round-trip functions. -/
structure SetEquivalence (P Q : Pk1Pca) where
  forward : SetFunctor P Q
  backward : SetFunctor Q P
  unit : SetIso (SetFunctor.identity P) (forward.comp backward)
  counit : SetIso (backward.comp forward) (SetFunctor.identity Q)

namespace SetEquivalence

/-- Forget the over-Set restriction and obtain the existing category equivalence. -/
def toEquivalence {P Q : Pk1Pca} (E : SetEquivalence P Q) : AsmGen.Equivalence P Q where
  forward := E.forward.toFunctor
  backward := E.backward.toFunctor
  unit := E.unit.toNatIso
  counit := E.counit.toNatIso

/-- Reverse the equivalence, retaining identity component functions. -/
def symm {P Q : Pk1Pca} (E : SetEquivalence P Q) : SetEquivalence Q P :=
  ⟨E.backward, E.forward, E.counit.symm, E.unit.symm⟩

/-- The outward unit component, with its underlying function fixed. -/
def unitHom {P Q : Pk1Pca} (E : SetEquivalence P Q) (X : AsmGen.Asm P) :
    AsmGen.Hom X (E.backward.obj (E.forward.obj X)) :=
  ⟨fun x => x, E.unit.hom X⟩

/-- The inward unit component. -/
def unitInv {P Q : Pk1Pca} (E : SetEquivalence P Q) (X : AsmGen.Asm P) :
    AsmGen.Hom (E.backward.obj (E.forward.obj X)) X :=
  ⟨fun x => x, E.unit.inv X⟩

/-- The inward counit component. -/
def counitHom {P Q : Pk1Pca} (E : SetEquivalence P Q) (X : AsmGen.Asm Q) :
    AsmGen.Hom (E.forward.obj (E.backward.obj X)) X :=
  ⟨fun x => x, E.counit.hom X⟩

/-- The outward counit component. -/
def counitInv {P Q : Pk1Pca} (E : SetEquivalence P Q) (X : AsmGen.Asm Q) :
    AsmGen.Hom X (E.forward.obj (E.backward.obj X)) :=
  ⟨fun x => x, E.counit.inv X⟩

end SetEquivalence

/-- Concrete preservation properties sufficient for assembly reconstruction.
Each comparison has the identity underlying function on its displayed carrier. -/
structure PreservesPresentations {P Q : Pk1Pca} (F : SetFunctor P Q) : Prop where
  products : ∀ X Y, ∃ t,
    AsmGen.Tracks (asmProd (F.obj X) (F.obj Y)) (F.obj (asmProd X Y)) t (fun x => x)
  restrictions : ∀ X S, ∃ t,
    AsmGen.Tracks (restrict (F.obj X) S) (F.obj (restrict X S)) t (fun x => x)
  codiscretes : ∀ C, ∃ t,
    AsmGen.Tracks (codiscrete Q C) (F.obj (codiscrete P C)) t (fun x => x)
  covers : ∀ {X Y} (f : AsmGen.Hom X Y), Cover f → Cover (F.map f)

/-- Equivalences over sets preserve all the concrete presentation data.
The cover argument uses descent along the original cover and the image of
its mapped morphism. -/
theorem SetEquivalence.preservesForward {P Q : Pk1Pca} (E : SetEquivalence P Q) :
    PreservesPresentations E.forward := by
  let F := E.forward
  let G := E.backward
  constructor
  · intro X Y
    let Z := asmProd (F.obj X) (F.obj Y)
    let f := AsmGen.comp (E.unitInv X) (G.map (asmFst (F.obj X) (F.obj Y)))
    let g := AsmGen.comp (E.unitInv Y) (G.map (asmSnd (F.obj X) (F.obj Y)))
    let h := AsmGen.comp (F.map (asmPair f g)) (E.counitInv Z)
    exact h.tracked
  · intro X S
    let Z := restrict (F.obj X) S
    let f := AsmGen.comp (E.unitInv X) (G.map (restrictIncl (F.obj X) S))
    let g := restrictLift f S (fun z => z.property)
    let h := AsmGen.comp (F.map g) (E.counitInv Z)
    exact h.tracked
  · intro C
    let Z := codiscrete Q C
    let h := AsmGen.comp (F.map (toCodiscrete (X := G.obj Z) (fun x => x)))
      (E.counitInv Z)
    exact h.tracked
  · intro X Y f hf
    have hs : ∀ y, ∃ x, (F.map f).fn x = y := cover_surjective (f := f) hf
    let Z := imageAsm (F.map f) hs
    let g := AsmGen.comp (G.map (imageMap (F.map f) hs)) (E.unitHom X)
    let d := cover_descend f hf g (fun y => y) (fun _ => rfl)
    let h := AsmGen.comp (E.counitHom Z) (F.map d)
    obtain ⟨t, ht⟩ := h.tracked
    refine ⟨t, fun y a ha => ?_⟩
    obtain ⟨b, hab, x, hx, hb⟩ := ht y a ha
    exact ⟨x, b, hx, hab, hb⟩

/-- The same preservation theorem applies to the inverse functor. -/
theorem SetEquivalence.preservesBackward {P Q : Pk1Pca} (E : SetEquivalence P Q) :
    PreservesPresentations E.backward := E.symm.preservesForward

end

end TreeCalculus.Goi
