/-
# Agreement of generic and existing tree assemblies

`toTree` and `ofTree` are the object actions of functors between generic
assemblies over `pk1Tree` and `Tree.Asm` from `Tripos`. Their morphism
actions `toTreeHom` and `ofTreeHom` keep the function and its tracking proof:
**`tracks_tree_iff`** states that the tracking predicates coincide.

**`ofTree_toTree`** and **`toTree_ofTree`** give inverse object maps.
**`ofTreeHom_toTreeHom`** and **`toTreeHom_ofTreeHom`** give inverse maps on
hom-sets. The four identity/composition laws state concretely that these
maps are inverse functors, hence an isomorphism of the two categories.
No existing tree-specific assembly definition or proof is changed.

Not proved here. This comparison does not identify chosen product or
terminal objects, extend to general realizability toposes, build a PCA of
trees on interaction nets, or settle any reflection conjecture.
-/
import TreeCalculus.AsmGenCore
import TreeCalculus.Tripos

namespace TreeCalculus.AsmGen

/-- Object action from generic tree assemblies to the existing assemblies. -/
def toTree (X : Asm pk1Tree) : Tree.Asm :=
  ⟨X.carrier, X.real, X.inhab⟩

/-- Object action from existing tree assemblies to generic assemblies. -/
def ofTree (X : Tree.Asm) : Asm pk1Tree :=
  ⟨X.carrier, X.real, X.inhab⟩

/-- The generic and existing tree tracking predicates are identical. -/
theorem tracks_tree_iff (X Y : Asm pk1Tree) (e : Tree)
    (f : X.carrier → Y.carrier) :
    Tracks X Y e f ↔ Tree.Asm.Tracks (toTree X) (toTree Y) e f := Iff.rfl

/-- Morphism action of the functor to existing tree assemblies. -/
def toTreeHom {X Y : Asm pk1Tree} (f : Hom X Y) :
    Tree.Asm.Hom (toTree X) (toTree Y) := ⟨f.fn, f.tracked⟩

/-- Morphism action of the functor from existing tree assemblies. -/
def ofTreeHom {X Y : Tree.Asm} (f : Tree.Asm.Hom X Y) :
    Hom (ofTree X) (ofTree Y) := ⟨f.fn, f.tracked⟩

/-- The object maps are inverse on generic assemblies. -/
theorem ofTree_toTree (X : Asm pk1Tree) : ofTree (toTree X) = X := rfl

/-- The object maps are inverse on existing assemblies. -/
theorem toTree_ofTree (X : Tree.Asm) : toTree (ofTree X) = X := rfl

/-- The hom-set maps are inverse on generic morphisms. -/
theorem ofTreeHom_toTreeHom {X Y : Asm pk1Tree} (f : Hom X Y) :
    ofTreeHom (toTreeHom f) = f := Hom.ext rfl

/-- The hom-set maps are inverse on existing morphisms. -/
theorem toTreeHom_ofTreeHom {X Y : Tree.Asm} (f : Tree.Asm.Hom X Y) :
    toTreeHom (ofTreeHom f) = f := Tree.Asm.Hom.ext rfl

/-- The forward object and morphism actions preserve identity. -/
theorem toTree_id (X : Asm pk1Tree) :
    toTreeHom (id X) = Tree.Asm.id (toTree X) := Tree.Asm.Hom.ext rfl

/-- The backward object and morphism actions preserve identity. -/
theorem ofTree_id (X : Tree.Asm) :
    ofTreeHom (Tree.Asm.id X) = id (ofTree X) := Hom.ext rfl

/-- The forward object and morphism actions preserve composition. -/
theorem toTree_comp {X Y Z : Asm pk1Tree} (g : Hom Y Z) (f : Hom X Y) :
    toTreeHom (comp g f) = Tree.Asm.comp (toTreeHom g) (toTreeHom f) :=
  Tree.Asm.Hom.ext rfl

/-- The backward object and morphism actions preserve composition. -/
theorem ofTree_comp {X Y Z : Tree.Asm} (g : Tree.Asm.Hom Y Z) (f : Tree.Asm.Hom X Y) :
    ofTreeHom (Tree.Asm.comp g f) = comp (ofTreeHom g) (ofTreeHom f) := Hom.ext rfl

end TreeCalculus.AsmGen
