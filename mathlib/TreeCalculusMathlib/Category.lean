/-
# The realizability topos and the assemblies as Mathlib categories

Checked against Mathlib v4.34.1.

Everything here is a thin wrapper. The mathematical content (the quotient of
functional relations, and the category laws as equations) is proved and
checked in the core library, in `TreeCalculus/Category.lean`. What can go
wrong in this file is only the spelling of Mathlib's interface.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import TreeCalculus

open CategoryTheory

namespace TreeCalculus.Tree

/-! ## The topos -/

namespace RObj

/-- The realizability topos over trees, as a category. Morphisms are
functional relations up to equivalence (`RObj.Mor`). -/
instance : Category RObj where
  Hom := Mor
  id := Mor.id
  comp := Mor.comp
  id_comp := Mor.id_comp
  comp_id := Mor.comp_id
  assoc := Mor.assoc

/-- The terminal object. -/
def oneIsTerminal : Limits.IsTerminal one :=
  Limits.IsTerminal.ofUniqueHom (fun X => Mor.of (toOne X))
    (fun _ f => Mor.toOne_unique f _)

end RObj

/-! ## Assemblies -/

namespace Asm

/-- Assemblies and tracked functions. The laws hold by `rfl` in the core
library; note that the core `Asm.comp g f` is "first `f`, then `g`". -/
instance : Category Asm where
  Hom := Hom
  id := Asm.id
  comp f g := Asm.comp g f
  id_comp f := Asm.comp_id f
  comp_id f := Asm.id_comp f
  assoc f g h := (Asm.comp_assoc h g f).symm

end Asm

/-! ## Assemblies inside the topos -/

namespace RObj

/-- The inclusion of assemblies into the topos. -/
def inclusion : Asm ⥤ RObj where
  obj := ofAsm
  map f := Mor.of (graph f)
  map_id X := Mor.sound (graph_id X)
  map_comp f g := Mor.sound (graph_comp g f)

/-- The inclusion reflects equality of assembly morphisms. -/
instance : inclusion.Faithful where
  map_injective := fun {_X _Y} f g h => graph_faithful f g (Mor.exact h)

/-- Every topos morphism between assemblies is represented by a tracked function. -/
instance : inclusion.Full where
  map_surjective := fun {_X _Y} m => Quotient.inductionOn m fun H => by
    obtain ⟨f, hf⟩ := graph_full H
    exact ⟨f, Mor.sound hf⟩

/-
The later bridge modules supply:
* `FiniteLimits`: terminal objects, binary products, equalizers, finite limits;
* `Classifier`: the Mathlib subobject classifier for arbitrary monomorphisms;
* `PowerObjects`: categorical power-object universality and `elementary_topos`;
* `Projectives`: covers are epis, enough projectives, and unique tracked descent.
* `PartitionedRelations`: equivalence with the explicit category of partitioned
  assemblies with realized equivalence relations and tracked maps modulo equality.

The abstract lex-to-exact universal property is left as a documented TODO,
as requested; Mathlib v4.34.1 has no exact-completion construction.
-/

end RObj

end TreeCalculus.Tree
