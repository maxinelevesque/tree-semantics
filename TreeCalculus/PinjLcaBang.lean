/-
# Coherent countable copies of partial injections

**`tensorator_natural`**, **`tensorator_assoc`**, **`tensorator_left`**,
**`tensorator_right`** and **`tensorator_swap`** prove all strong symmetric
monoidal coherence equations for `bang`. **`bangStrongTraced`** records
these equations, the functor laws, the two inverse laws and preservation
of trace. Composition is in execution order.

This is the functor used in Abramsky--Haghverdi--Scott (2002),
Definition 4.1 and Proposition 5.2, and Haghverdi--Scott (2006), Example 8.
The tensor is disjoint sum; the unit comparison has empty domain and
codomain. The trace proof is imported from frozen phase-a `PinjLcaData`.

Not proved here. The four exponential retractions are in the next module.
No Int category, combinator equations, LCA or PCA is asserted here.
-/
import TreeCalculus.PinjLcaData

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- The countable-copy functor preserves relational converse. -/
theorem bang_dagger (f : Map A B) : bang (dagger f) = dagger (bang f) := by
  apply ext
  intro x y
  change (x.1 = y.1 ∧ f.rel y.2 x.2) ↔ (y.1 = x.1 ∧ f.rel y.2 x.2)
  exact and_congr eq_comm Iff.rfl

/-- Copying a total graph keeps the index fixed. -/
theorem graph_bang {f : Map A B} {e : A → B} (hf : Monoidal.Graph f e) :
    Monoidal.Graph (bang f) (fun x => (x.1, e x.2)) := by
  intro x y
  change (x.1 = y.1 ∧ f.rel x.2 y.2) ↔ (x.1, e x.2) = y
  rw [hf, Prod.mk.injEq]

theorem graph_tensorator : Monoidal.Graph (tensorator A B) collect := fun _ _ => Iff.rfl

/-- The unit comparison for countable copies. -/
def bangUnit : Map Empty (bangObj Empty) := emptyEmbed _

theorem graph_bangUnit : Monoidal.Graph bangUnit (fun e => Empty.elim e) := fun e => nomatch e

/-- The empty unit comparison is a two-sided isomorphism. -/
theorem bangUnit_inverse :
    comp bangUnit (dagger bangUnit) = id Empty ∧
    comp (dagger bangUnit) bangUnit = id (bangObj Empty) := by
  constructor
  · apply ext; intro e; cases e
  · apply ext; intro x; cases x.2

/-- Naturality of the tensor comparison, including partial domains. -/
theorem tensorator_natural (f : Map A B) (g : Map C D) :
    comp (sum (bang f) (bang g)) (tensorator B D) =
      comp (tensorator A C) (bang (sum f g)) := by
  apply ext
  intro x y
  rcases y with ⟨n, b | d⟩
  · have hp := Monoidal.graph_post (graph_tensorator (A := B) (B := D))
      (sum (bang f) (bang g)) x (.inl (n, b))
    simp only [collect] at hp
    rw [hp, Monoidal.graph_pre graph_tensorator]
    rcases x with (⟨m, a⟩ | ⟨m, c⟩)
    · rfl
    · simp [bang, prod, sum, collect]
  · have hp := Monoidal.graph_post (graph_tensorator (A := B) (B := D))
      (sum (bang f) (bang g)) x (.inr (n, d))
    simp only [collect] at hp
    rw [hp, Monoidal.graph_pre graph_tensorator]
    rcases x with (⟨m, a⟩ | ⟨m, c⟩)
    · simp [bang, prod, sum, collect]
    · rfl

/-- The tensor comparison commutes with reassociation. -/
theorem tensorator_assoc (A : Type u) (B : Type v) (C : Type w) :
    comp (comp (sum (tensorator A B) (id (bangObj C))) (tensorator (A ⊕ B) C))
        (bang (sumAssoc A B C)) =
      comp (comp (sumAssoc (bangObj A) (bangObj B) (bangObj C))
        (sum (id (bangObj A)) (tensorator B C))) (tensorator A (B ⊕ C)) := by
  refine Monoidal.graph_ext
    (Monoidal.graph_comp (Monoidal.graph_comp
      (Monoidal.graph_sum graph_tensorator Monoidal.graph_id) graph_tensorator)
      (graph_bang Monoidal.graph_assoc))
    (Monoidal.graph_comp (Monoidal.graph_comp Monoidal.graph_assoc
      (Monoidal.graph_sum Monoidal.graph_id graph_tensorator)) graph_tensorator) ?_
  intro x
  rcases x with ((⟨n, a⟩ | ⟨n, b⟩) | ⟨n, c⟩) <;> rfl

/-- Left unit coherence of countable copies. -/
theorem tensorator_left (A : Type u) :
    comp (comp (sum bangUnit (id (bangObj A))) (tensorator Empty A))
        (bang (sumUnit A)) = sumUnit (bangObj A) := by
  refine Monoidal.graph_ext
    (Monoidal.graph_comp (Monoidal.graph_comp
      (Monoidal.graph_sum graph_bangUnit Monoidal.graph_id) graph_tensorator)
      (graph_bang Monoidal.graph_left)) Monoidal.graph_left ?_
  intro x
  cases x with
  | inl e => cases e
  | inr a => rfl

/-- Right unit coherence of countable copies. -/
theorem tensorator_right (A : Type u) :
    comp (comp (sum (id (bangObj A)) bangUnit) (tensorator A Empty))
        (bang (Monoidal.rightUnit A)) = Monoidal.rightUnit (bangObj A) := by
  refine Monoidal.graph_ext
    (Monoidal.graph_comp (Monoidal.graph_comp
      (Monoidal.graph_sum Monoidal.graph_id graph_bangUnit) graph_tensorator)
      (graph_bang Monoidal.graph_right)) Monoidal.graph_right ?_
  intro x
  cases x with
  | inl a => rfl
  | inr e => cases e

/-- Symmetry coherence of countable copies. -/
theorem tensorator_swap (A : Type u) (B : Type v) :
    comp (tensorator A B) (bang (sumSwap A B)) =
      comp (sumSwap (bangObj A) (bangObj B)) (tensorator B A) := by
  refine Monoidal.graph_ext (Monoidal.graph_comp graph_tensorator (graph_bang Monoidal.graph_swap))
    (Monoidal.graph_comp Monoidal.graph_swap graph_tensorator) ?_
  intro x
  rcases x with (⟨n, a⟩ | ⟨n, b⟩) <;> rfl

/-- A certificate for this particular endofunctor on small types, with all
strong symmetric monoidal functor and trace requirements explicit. -/
structure BangStrongTraced : Prop where
  identity : ∀ A : Type, bang (id A) = id (bangObj A)
  composition : ∀ {A B C : Type} (f : Map A B) (g : Map B C),
    comp (bang f) (bang g) = bang (comp f g)
  tensor_inverse : ∀ A B : Type,
    comp (tensorator A B) (dagger (tensorator A B)) = id (bangObj A ⊕ bangObj B) ∧
    comp (dagger (tensorator A B)) (tensorator A B) = id (bangObj (A ⊕ B))
  unit_inverse : comp bangUnit (dagger bangUnit) = id Empty ∧
    comp (dagger bangUnit) bangUnit = id (bangObj Empty)
  naturality : ∀ {A B C D : Type} (f : Map A B) (g : Map C D),
    comp (sum (bang f) (bang g)) (tensorator B D) =
      comp (tensorator A C) (bang (sum f g))
  associativity : ∀ A B C : Type,
    comp (comp (sum (tensorator A B) (id (bangObj C))) (tensorator (A ⊕ B) C))
      (bang (sumAssoc A B C)) =
    comp (comp (sumAssoc (bangObj A) (bangObj B) (bangObj C))
      (sum (id (bangObj A)) (tensorator B C))) (tensorator A (B ⊕ C))
  left_unit : ∀ A : Type,
    comp (comp (sum bangUnit (id (bangObj A))) (tensorator Empty A))
      (bang (sumUnit A)) = sumUnit (bangObj A)
  right_unit : ∀ A : Type,
    comp (comp (sum (id (bangObj A)) bangUnit) (tensorator A Empty))
      (bang (Monoidal.rightUnit A)) = Monoidal.rightUnit (bangObj A)
  symmetry : ∀ A B : Type,
    comp (tensorator A B) (bang (sumSwap A B)) =
      comp (sumSwap (bangObj A) (bangObj B)) (tensorator B A)
  traced : ∀ {A B U : Type} (f : Map (A ⊕ U) (B ⊕ U)),
    bang (trace f) = trace (feedback f)

/-- Every field is proved, including partial-map naturality and trace. -/
theorem bangStrongTraced : BangStrongTraced := {
  identity := bang_identity
  composition := bang_composition
  tensor_inverse := tensorator_inverse
  unit_inverse := bangUnit_inverse
  naturality := tensorator_natural
  associativity := tensorator_assoc
  left_unit := tensorator_left
  right_unit := tensorator_right
  symmetry := tensorator_swap
  traced := bang_trace }

end TreeCalculus.Pinj.Lca
