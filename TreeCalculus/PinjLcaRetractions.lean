/-
# Monoidal natural retractions for all four exponential rules

**`MonoidalRetraction`** requires a split embedding with natural embedding
and projection, tensor compatibility in both directions, and unit
compatibility in both directions. **`exponentialRetractions`** supplies
all four pairs of Abramsky--Haghverdi--Scott (2002), Definition 4.1,
using the maps of Proposition 5.2. The source tensor comparisons are the
identity, composite, middle-four exchange, and constant-unit comparisons,
respectively. No strictness convention hides these transports.

Not proved here. Retraction pairs are not asserted to satisfy comonad or
comonoid equations, which AHS02 does not require. The construction of the
Int category, all eight LCA equations and the induced PCA remain separate.
-/
import TreeCalculus.PinjLcaExponential

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w}

/-- The composite of two dagger isomorphisms is again a dagger isomorphism. -/
theorem composite_inverse (f : Map A B) (g : Map B C)
    (hf : comp f (dagger f) = id A ∧ comp (dagger f) f = id B)
    (hg : comp g (dagger g) = id B ∧ comp (dagger g) g = id C) :
    comp (comp f g) (dagger (comp f g)) = id A ∧
    comp (dagger (comp f g)) (comp f g) = id C := by
  constructor
  · rw [dagger_comp, comp_assoc, ← comp_assoc g, hg.1, id_comp, hf.1]
  · rw [dagger_comp, comp_assoc, ← comp_assoc (dagger f), hf.2, id_comp, hg.2]

/-- Copying preserves both inverse equations. -/
theorem bang_inverse (f : Map A B)
    (hf : comp f (dagger f) = id A ∧ comp (dagger f) f = id B) :
    comp (bang f) (dagger (bang f)) = id (bangObj A) ∧
    comp (dagger (bang f)) (bang f) = id (bangObj B) := by
  constructor
  · rw [← bang_dagger, bang_composition, hf.1, bang_identity]
  · rw [← bang_dagger, bang_composition, hf.2, bang_identity]

/-- The composite functor has an invertible tensor comparison. -/
theorem doubleTensor_inverse (A : Type u) (B : Type v) :
    comp (doubleTensor A B) (dagger (doubleTensor A B)) =
      id (bangObj (bangObj A) ⊕ bangObj (bangObj B)) ∧
    comp (dagger (doubleTensor A B)) (doubleTensor A B) =
      id (bangObj (bangObj (A ⊕ B))) :=
  composite_inverse _ _ (tensorator_inverse _ _) (bang_inverse _ (tensorator_inverse _ _))

/-- The inverse of middle-four exchange. -/
def unmiddleFour {X : Type u} {Y : Type v} :
    ((X ⊕ Y) ⊕ (X ⊕ Y)) → ((X ⊕ X) ⊕ (Y ⊕ Y))
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr b) => .inr (.inl b)
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr b) => .inr (.inr b)

/-- Middle-four exchange has the expected dagger inverse. -/
theorem fourExchange_inverse (X : Type u) (Y : Type v) :
    comp (fourExchange X Y) (dagger (fourExchange X Y)) = id ((X ⊕ X) ⊕ (Y ⊕ Y)) ∧
    comp (dagger (fourExchange X Y)) (fourExchange X Y) = id ((X ⊕ Y) ⊕ (X ⊕ Y)) :=
  ⟨Monoidal.graph_retract (fun _ _ => Iff.rfl),
    Monoidal.graph_inverse (fun _ _ => Iff.rfl) unmiddleFour
      (by intro x; rcases x with ((a | b) | (a | b)) <;> rfl)⟩

/-- Tensoring two dagger isomorphisms gives a dagger isomorphism. -/
theorem sum_inverse (f : Map A B) {X : Type w} {Y : Type z} (g : Map X Y)
    (hf : comp f (dagger f) = id A ∧ comp (dagger f) f = id B)
    (hg : comp g (dagger g) = id X ∧ comp (dagger g) g = id Y) :
    comp (sum f g) (dagger (sum f g)) = id (A ⊕ X) ∧
    comp (dagger (sum f g)) (sum f g) = id (B ⊕ Y) := by
  constructor
  · rw [dagger_sum, sum_comp, hf.1, hg.1, sum_id]
  · rw [dagger_sum, sum_comp, hf.2, hg.2, sum_id]

/-- The pointwise tensor functor has an invertible tensor comparison. -/
theorem splitTensor_inverse (A : Type u) (B : Type v) :
    comp (splitTensor A B) (dagger (splitTensor A B)) =
      id ((bangObj A ⊕ bangObj A) ⊕ (bangObj B ⊕ bangObj B)) ∧
    comp (dagger (splitTensor A B)) (splitTensor A B) =
      id (bangObj (A ⊕ B) ⊕ bangObj (A ⊕ B)) :=
  composite_inverse _ _ (fourExchange_inverse _ _)
    (sum_inverse _ _ (tensorator_inverse _ _) (tensorator_inverse _ _))

/-- Data for one of the four standard source functors. The target is `T`.
The projection is explicitly the dagger of the embedding. -/
structure MonoidalRetraction
    (S : Type → Type)
    (act : {A B : Type} → Map A B → Map (S A) (S B))
    (tensor : (A B : Type) → Map (S A ⊕ S B) (S (A ⊕ B)))
    (unit : Map Empty (S Empty)) where
  embed : (A : Type) → Map (S A) (bangObj A)
  retract : ∀ A, comp (embed A) (dagger (embed A)) = id (S A)
  natural_embed : ∀ {A B} (f : Map A B),
    comp (act f) (embed B) = comp (embed A) (bang f)
  natural_project : ∀ {A B} (f : Map A B),
    comp (bang f) (dagger (embed B)) = comp (dagger (embed A)) (act f)
  tensor_embed : ∀ A B,
    comp (tensor A B) (embed (A ⊕ B)) = comp (sum (embed A) (embed B)) (tensorator A B)
  tensor_project : ∀ A B,
    comp (sum (dagger (embed A)) (dagger (embed B))) (tensor A B) =
      comp (tensorator A B) (dagger (embed (A ⊕ B)))
  unit_embed : comp unit (embed Empty) = bangUnit
  unit_project : comp bangUnit (dagger (embed Empty)) = unit

/-- Unit comparison of `TT`. -/
def doubleUnit := comp bangUnit (bang bangUnit)

/-- Unit comparison of `T ⊗ T`. -/
def splitUnit := comp (dagger (sumUnit Empty)) (sum bangUnit bangUnit)

/-- Both directions of naturality and monoidality for digging. -/
def diggingRetraction : MonoidalRetraction
    (fun A => bangObj (bangObj A)) (fun f => bang (bang f)) doubleTensor doubleUnit where
  embed := dig
  retract A := (exponential_retracts A).1
  natural_embed := dig_natural
  natural_project := by
    intro A B f
    simpa only [bang_dagger, dagger_comp, dagger_dagger] using
      (congrArg dagger (dig_natural (dagger f))).symm
  tensor_embed := dig_monoidal
  tensor_project A B := by
    rw [← dagger_sum]
    exact reverse_square (doubleTensor_inverse A B).2 (tensorator_inverse A B).1
      (dig_monoidal A B)
  unit_embed := by apply ext; intro e; cases e
  unit_project := by apply ext; intro e; cases e

/-- Both directions of naturality and monoidality for dereliction. -/
def derelictionRetraction : MonoidalRetraction
    (fun A => A) (fun f => f) (fun A B => id (A ⊕ B)) (id Empty) where
  embed := der
  retract A := (exponential_retracts A).2.1
  natural_embed := der_natural
  natural_project := by
    intro A B f
    simpa only [bang_dagger, dagger_comp, dagger_dagger] using
      (congrArg dagger (der_natural (dagger f))).symm
  tensor_embed A B := by rw [id_comp]; exact der_monoidal A B
  tensor_project A B := by
    rw [← dagger_sum]
    exact reverse_square (by rw [dagger_id, id_comp]) (tensorator_inverse A B).1
      (by rw [id_comp]; exact der_monoidal A B)
  unit_embed := by apply ext; intro e; cases e
  unit_project := by apply ext; intro e; cases e

/-- Both directions of naturality and monoidality for contraction. -/
def contractionRetraction : MonoidalRetraction
    (fun A => bangObj A ⊕ bangObj A) (fun f => sum (bang f) (bang f)) splitTensor splitUnit where
  embed := con
  retract A := (exponential_retracts A).2.2.1
  natural_embed := con_natural
  natural_project := by
    intro A B f
    simpa only [bang_dagger, dagger_comp, dagger_dagger, dagger_sum] using
      (congrArg dagger (con_natural (dagger f))).symm
  tensor_embed := con_monoidal
  tensor_project A B := by
    rw [← dagger_sum]
    exact reverse_square (splitTensor_inverse A B).2 (tensorator_inverse A B).1
      (con_monoidal A B)
  unit_embed := by apply ext; intro e; cases e
  unit_project := by apply ext; intro e; cases e

/-- Both directions of naturality and monoidality for weakening. -/
def weakeningRetraction : MonoidalRetraction
    (fun _ => Empty) (fun _ => id Empty) (fun _ _ => sumUnit Empty) (id Empty) where
  embed := weak
  retract A := (exponential_retracts A).2.2.2
  natural_embed := weak_natural
  natural_project := by
    intro A B f
    simpa only [bang_dagger, dagger_comp, dagger_dagger, dagger_id] using
      (congrArg dagger (weak_natural (dagger f))).symm
  tensor_embed := weak_monoidal
  tensor_project A B := by
    rw [← dagger_sum]
    exact reverse_square (Monoidal.left_inverse Empty).2 (tensorator_inverse A B).1
      (weak_monoidal A B)
  unit_embed := by apply ext; intro e; cases e
  unit_project := by apply ext; intro e; cases e

/-- Exactly the four monoidal natural retraction pairs in AHS02 Definition 4.1. -/
structure ExponentialRetractions where
  digging : MonoidalRetraction (fun A => bangObj (bangObj A))
    (fun f => bang (bang f)) doubleTensor doubleUnit
  dereliction : MonoidalRetraction (fun A => A)
    (fun f => f) (fun A B => id (A ⊕ B)) (id Empty)
  contraction : MonoidalRetraction (fun A => bangObj A ⊕ bangObj A)
    (fun f => sum (bang f) (bang f)) splitTensor splitUnit
  weakening : MonoidalRetraction (fun _ => Empty)
    (fun _ => id Empty) (fun _ _ => sumUnit Empty) (id Empty)

/-- All four pairs, with every equation proved. -/
def exponentialRetractions : ExponentialRetractions where
  digging := diggingRetraction
  dereliction := derelictionRetraction
  contraction := contractionRetraction
  weakening := weakeningRetraction

end TreeCalculus.Pinj.Lca
