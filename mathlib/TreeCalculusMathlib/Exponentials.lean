/-
# Cartesian closure, and the topos as one Mathlib statement

The core module `TreeCalculus/Exponential.lean` constructs `Y^X` with
evaluation and a transpose, unique up to equality. Here those are read on the
quotient category: the chosen products make `RObj` a
`CartesianMonoidalCategory`, each `X` is `Closed`, so `RObj` is
`MonoidalClosed`, which is Mathlib's reading of "cartesian closed". Together
with `HasFiniteLimits` and `HasSubobjectClassifier` this is the standard
definition of an elementary topos; Mathlib v4.34.1 has no class for it, so
`ElementaryTopos` is stated here in Mathlib's vocabulary and `RObj` is shown
to be one.
-/
import TreeCalculusMathlib.Classifier
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TreeCalculus.Tree.RObj

/-! ## The chosen products as a monoidal structure -/

/-- The core's terminal object and binary products, as a cartesian monoidal
structure on the realizability category. `X ⊗ Y` is `prod X Y` and `𝟙_ RObj`
is `one`, definitionally. -/
noncomputable instance cartesianMonoidal : CartesianMonoidalCategory RObj :=
  CartesianMonoidalCategory.ofChosenFiniteProducts ⟨asEmptyCone one, oneIsTerminal⟩
    (fun X Y => ⟨_, productIsLimit X Y⟩)

theorem tensorObj_eq (X Y : RObj) : X ⊗ Y = prod X Y := rfl

theorem fst_eq (X Y : RObj) : CartesianMonoidalCategory.fst X Y = Mor.of (fstR X Y) := rfl

theorem snd_eq (X Y : RObj) : CartesianMonoidalCategory.snd X Y = Mor.of (sndR X Y) := rfl

/-- Right whiskering by `X` is the core's `G × id`. -/
theorem whiskerRight_of {Z Z' : RObj} (G : FRel Z Z') (X : RObj) :
    (Mor.of G ▷ X : Z ⊗ X ⟶ Z' ⊗ X) = Mor.of (pairR (comp G (fstR Z X)) (sndR Z X)) := by
  change Mor.pair (Mor.of (fstR Z X) ≫ Mor.of G) (Mor.of (sndR Z X) ≫ 𝟙 X) = _
  rw [Category.comp_id]
  rfl

/-! ## Evaluation and transpose on the quotient -/

/-- Evaluation `Y^X ⊗ X ⟶ Y`. -/
noncomputable def evM (X Y : RObj) : exp X Y ⊗ X ⟶ Y := Mor.of (evR X Y)

/-- The transpose of `f : Z ⊗ X ⟶ Y`. -/
noncomputable def curryM {Z X Y : RObj} (f : Z ⊗ X ⟶ Y) : Z ⟶ exp X Y :=
  Mor.of (curryR (Mor.rep f))

theorem uncurry_eq {Z X Y : RObj} (g : Z ⟶ exp X Y) :
    (g ▷ X) ≫ evM X Y = Mor.of (uncurryR (Mor.rep g)) := by
  conv_lhs => rw [← Mor.of_rep g]
  rw [whiskerRight_of]
  rfl

/-- **β on the quotient.** -/
theorem curryM_beta {Z X Y : RObj} (f : Z ⊗ X ⟶ Y) : (curryM f ▷ X) ≫ evM X Y = f := by
  rw [uncurry_eq]
  have h : (Mor.rep (curryM f)).Equiv (curryR (Mor.rep f)) := Mor.exact (Mor.of_rep _)
  calc Mor.of (uncurryR (Mor.rep (curryM f)))
      = Mor.of (uncurryR (curryR (Mor.rep f))) := Mor.sound (uncurryR_congr h)
    _ = Mor.of (Mor.rep f) := Mor.sound (exp_beta _)
    _ = f := Mor.of_rep f

/-- **Uniqueness on the quotient.** -/
theorem curryM_unique {Z X Y : RObj} (f : Z ⊗ X ⟶ Y) (g : Z ⟶ exp X Y)
    (h : (g ▷ X) ≫ evM X Y = f) : g = curryM f := by
  rw [uncurry_eq] at h
  have h' : (uncurryR (Mor.rep g)).Equiv (Mor.rep f) := Mor.exact (h.trans (Mor.of_rep f).symm)
  calc g = Mor.of (Mor.rep g) := (Mor.of_rep g).symm
    _ = Mor.of (curryR (Mor.rep f)) := Mor.sound (exp_unique _ _ h')

theorem curryM_natural {Z' Z X Y : RObj} (f : Z' ⟶ Z) (g : Z ⊗ X ⟶ Y) :
    curryM ((f ▷ X) ≫ g) = f ≫ curryM g := by
  symm
  apply curryM_unique
  rw [comp_whiskerRight, Category.assoc, curryM_beta]

/-! ## Closure for the left tensor -/

/-- The symmetry `X ⊗ Z ⟶ Z ⊗ X`. -/
noncomputable def swapM (X Z : RObj) : X ⊗ Z ⟶ Z ⊗ X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd X Z) (CartesianMonoidalCategory.fst X Z)

theorem swap_swap (X Z : RObj) : swapM X Z ≫ swapM Z X = 𝟙 (X ⊗ Z) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapM]

theorem swap_natural {Z' Z X : RObj} (f : Z' ⟶ Z) :
    swapM Z' X ≫ (X ◁ f) = (f ▷ X) ≫ swapM Z X := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapM]

/-- Hom-set bijection `(X ⊗ Z ⟶ Y) ≃ (Z ⟶ Y^X)`. -/
noncomputable def expHomEquiv (X Z Y : RObj) : (X ⊗ Z ⟶ Y) ≃ (Z ⟶ exp X Y) where
  toFun f := curryM (swapM Z X ≫ f)
  invFun g := swapM X Z ≫ (g ▷ X) ≫ evM X Y
  left_inv f := by
    show swapM X Z ≫ (curryM (swapM Z X ≫ f) ▷ X) ≫ evM X Y = f
    rw [curryM_beta, ← Category.assoc, swap_swap, Category.id_comp]
  right_inv g := by
    show curryM (swapM Z X ≫ swapM X Z ≫ (g ▷ X) ≫ evM X Y) = g
    symm
    apply curryM_unique
    rw [← Category.assoc, swap_swap, Category.id_comp]

theorem expHomEquiv_natural (X : RObj) {Z' Z Y : RObj} (f : Z' ⟶ Z) (g : X ⊗ Z ⟶ Y) :
    expHomEquiv X Z' Y ((tensorLeft X).map f ≫ g) = f ≫ expHomEquiv X Z Y g := by
  change curryM (swapM Z' X ≫ (X ◁ f) ≫ g) = f ≫ curryM (swapM Z X ≫ g)
  rw [← Category.assoc, swap_natural, Category.assoc, curryM_natural]

/-- Every object is exponentiable. -/
noncomputable instance closed (X : RObj) : Closed X where
  rightAdj := Adjunction.rightAdjointOfEquiv (fun Z Y => expHomEquiv X Z Y)
    (fun _ _ _ f g => expHomEquiv_natural X f g)
  adj := Adjunction.adjunctionOfEquivRight _ _

/-- **The realizability category is cartesian closed.** -/
noncomputable instance monoidalClosed : MonoidalClosed RObj where
  closed X := closed X

/-! ## The topos, as one statement -/

end TreeCalculus.Tree.RObj

namespace CategoryTheory

/-- An elementary topos, in Mathlib's vocabulary: finite limits, cartesian
closure, and a subobject classifier. Mathlib v4.34.1 has no such class. -/
class ElementaryTopos (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  hasFiniteLimits : Limits.HasFiniteLimits C
  monoidalClosed : MonoidalClosed C
  hasSubobjectClassifier : HasSubobjectClassifier C

end CategoryTheory

namespace TreeCalculus.Tree.RObj

/-- **The realizability category over trees is an elementary topos.** -/
noncomputable instance elementaryTopos : ElementaryTopos RObj :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem is_elementary_topos : Nonempty (ElementaryTopos RObj) := ⟨inferInstance⟩

end TreeCalculus.Tree.RObj
