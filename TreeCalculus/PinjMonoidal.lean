/-
# A core traced symmetric monoidal category of partial injections

**`TracedSymmetricMonoidal`** is a core interface containing category laws,
a tensor bifunctor, natural associator/unit/symmetry isomorphisms, both
hexagons, pentagon and triangle, and the six trace equations.
**`partialInjections`** fills every field using disjoint sum on small types
and W1's finite-path execution trace. Composition is in execution order.
Coherence lemmas in `PinjMonoidalCoherence` also allow mixed universes.

This is the symmetric specialization of Joyal--Street--Verity (1996),
section 2 (identity twist); our explicit transports replace the paper's
strictness convention. The trace equations also agree with
Haghverdi--Scott (2006), Definition 1.

Not proved here. A Mathlib category instance, the Int construction, a full
GoI situation, or an LCA. In particular this interface supplies no
exponential functor or exponential retractions.
-/
import TreeCalculus.PinjMonoidalCoherence

namespace TreeCalculus.Pinj.Monoidal

universe u v

/-- Category, coherent symmetric tensor, and JSV trace, with composition
in execution order. Inverses are specified separately from the forward maps. -/
structure TracedSymmetricMonoidal (Obj : Type u) (Hom : Obj → Obj → Type v) where
  ident : (A : Obj) → Hom A A
  seq : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensor : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  associator : (A B C : Obj) → Hom (tensorObj (tensorObj A B) C) (tensorObj A (tensorObj B C))
  unassociator : (A B C : Obj) → Hom (tensorObj A (tensorObj B C)) (tensorObj (tensorObj A B) C)
  leftUnitor : (A : Obj) → Hom (tensorObj unitObj A) A
  leftInverse : (A : Obj) → Hom A (tensorObj unitObj A)
  rightUnitor : (A : Obj) → Hom (tensorObj A unitObj) A
  rightInverse : (A : Obj) → Hom A (tensorObj A unitObj)
  braiding : (A B : Obj) → Hom (tensorObj A B) (tensorObj B A)
  tr : {A B U : Obj} → Hom (tensorObj A U) (tensorObj B U) → Hom A B
  identity_before : ∀ {A B} (f : Hom A B), seq (ident A) f = f
  identity_after : ∀ {A B} (f : Hom A B), seq f (ident B) = f
  associativity : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    seq (seq f g) h = seq f (seq g h)
  tensor_identity : ∀ A B, tensor (ident A) (ident B) = ident (tensorObj A B)
  tensor_composition : ∀ {A B C D E F} (f : Hom A B) (g : Hom B C)
    (h : Hom D E) (k : Hom E F),
    seq (tensor f h) (tensor g k) = tensor (seq f g) (seq h k)
  associator_inverse : ∀ A B C,
    seq (associator A B C) (unassociator A B C) = ident (tensorObj (tensorObj A B) C) ∧
    seq (unassociator A B C) (associator A B C) = ident (tensorObj A (tensorObj B C))
  left_unitor_inverse : ∀ A,
    seq (leftUnitor A) (leftInverse A) = ident (tensorObj unitObj A) ∧
    seq (leftInverse A) (leftUnitor A) = ident A
  right_unitor_inverse : ∀ A,
    seq (rightUnitor A) (rightInverse A) = ident (tensorObj A unitObj) ∧
    seq (rightInverse A) (rightUnitor A) = ident A
  associator_natural : ∀ {A B C A' B' C'} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    seq (tensor (tensor f g) h) (associator A' B' C') =
      seq (associator A B C) (tensor f (tensor g h))
  left_unitor_natural : ∀ {A B} (f : Hom A B),
    seq (tensor (ident unitObj) f) (leftUnitor B) = seq (leftUnitor A) f
  right_unitor_natural : ∀ {A B} (f : Hom A B),
    seq (tensor f (ident unitObj)) (rightUnitor B) = seq (rightUnitor A) f
  braiding_natural : ∀ {A B C D} (f : Hom A B) (g : Hom C D),
    seq (tensor f g) (braiding B D) = seq (braiding A C) (tensor g f)
  symmetry_law : ∀ A B, seq (braiding A B) (braiding B A) = ident (tensorObj A B)
  pentagon_law : ∀ A B C D,
    seq (associator (tensorObj A B) C D) (associator A B (tensorObj C D)) =
      seq (seq (tensor (associator A B C) (ident D)) (associator A (tensorObj B C) D))
        (tensor (ident A) (associator B C D))
  triangle_law : ∀ A B,
    seq (associator A unitObj B) (tensor (ident A) (leftUnitor B)) =
      tensor (rightUnitor A) (ident B)
  hexagon_law : ∀ A B C,
    seq (seq (associator A B C) (braiding A (tensorObj B C))) (associator B C A) =
      seq (seq (tensor (braiding A B) (ident C)) (associator B A C))
        (tensor (ident B) (braiding A C))
  hexagon_reverse_law : ∀ A B C,
    seq (braiding (tensorObj A B) C) (unassociator C A B) =
      seq (seq (seq (associator A B C) (tensor (ident A) (braiding B C)))
        (unassociator A C B)) (tensor (braiding A C) (ident B))
  trace_natural : ∀ {A B U C D} (l : Hom C A)
    (f : Hom (tensorObj A U) (tensorObj B U)) (r : Hom B D),
    tr (seq (seq (tensor l (ident U)) f) (tensor r (ident U))) = seq (seq l (tr f)) r
  trace_dinatural : ∀ {A B U V} (f : Hom (tensorObj A U) (tensorObj B V)) (g : Hom V U),
    tr (seq f (tensor (ident B) g)) = tr (seq (tensor (ident A) g) f)
  trace_unit : ∀ {A B} (f : Hom (tensorObj A unitObj) (tensorObj B unitObj)),
    tr f = seq (seq (rightInverse A) f) (rightUnitor B)
  trace_tensor : ∀ {A B U V}
    (f : Hom (tensorObj (tensorObj A U) V) (tensorObj (tensorObj B U) V)),
    tr (tr f) = tr (seq (seq (unassociator A U V) f) (associator B U V))
  trace_superpose : ∀ {A B U C D} (f : Hom (tensorObj A U) (tensorObj B U)) (g : Hom C D),
    tensor (tr f) g = tr
      (seq (seq
        (seq (associator A C U)
          (seq (tensor (ident A) (braiding C U)) (unassociator A U C)))
        (tensor f g))
        (seq (associator B U D)
          (seq (tensor (ident B) (braiding U D)) (unassociator B D U))))
  trace_yank : ∀ A, tr (braiding A A) = ident A

/-- W1's shuffles are involutive, including the displayed dagger transport. -/
theorem shuffle_dagger (A : Type u) (B : Type u) (C : Type u) :
    dagger (sumShuffle A B C) = sumShuffle A C B := by
  apply ext
  intro x y
  rw [dagger_rel, sumShuffle_rel, sumShuffle_rel]
  rcases x with ((a | c) | b) <;> rcases y with ((a | b) | c) <;>
    simp [shuffleTag, eq_comm]

/-- Partial injections on small types, with sum tensor and execution trace,
satisfy every field of the core traced symmetric monoidal interface. -/
def partialInjections : TracedSymmetricMonoidal Type Map where
  ident := id
  seq := comp
  tensorObj := Sum
  unitObj := Empty
  tensor := sum
  associator := sumAssoc
  unassociator A B C := dagger (sumAssoc A B C)
  leftUnitor := sumUnit
  leftInverse A := dagger (sumUnit A)
  rightUnitor := rightUnit
  rightInverse := emptyIn
  braiding := sumSwap
  tr := trace
  identity_before := id_comp
  identity_after := comp_id
  associativity := comp_assoc
  tensor_identity _ _ := sum_id
  tensor_composition := sum_comp
  associator_inverse := assoc_inverse
  left_unitor_inverse := left_inverse
  right_unitor_inverse := right_inverse
  associator_natural := assoc_naturality
  left_unitor_natural := left_naturality
  right_unitor_natural := right_naturality
  braiding_natural := swap_naturality
  symmetry_law := symmetry
  pentagon_law := pentagon
  triangle_law := triangle
  hexagon_law := hexagon
  hexagon_reverse_law := hexagon_reverse
  trace_natural := trace_naturality
  trace_dinatural := trace_sliding
  trace_unit := trace_vanishing_empty
  trace_tensor := trace_vanishing_sum
  trace_superpose := by
    intro A B U C D f g
    rw [trace_superposing f g, shuffle_dagger]
    rfl
  trace_yank _ := trace_yanking

end TreeCalculus.Pinj.Monoidal
