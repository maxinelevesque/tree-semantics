/-
# The presheaf topos and causal guarded recursion

For any small preorder, **`causalClassifier`** is Mathlib's presheaf
subobject classifier, and **`causalCartesianClosed`** records its cartesian
closed structure. For a well-founded partial order, `toFunctor` and
`ofFunctor` translate the core families with restriction maps to Mathlib
presheaves and back. Their object round trips are proved, and `homEquiv`
identifies morphisms.

`laterFunctor` is the compatible-predecessor-family endofunctor and `nextNat`
is its next natural transformation. **`presheaf_lob`** gives exactly one
compatible fixed section of every algebra `laterFunctor.obj X ⟶ X`, by
transferring `Causal.Presheaf.lob`. `later_agrees` identifies its fibres
with the core construction definitionally.

Not proved here. The stagewise realizability `Tree.PPred` comparison in `GuardedTopos`
is not settled: it needs a categorical presentation of realizability-valued
presheaves and the tripos-to-topos construction, beyond Type-valued families.
It also needs the claim that every omega-indexed presheaf of realizability
objects is a subquotient of a constant presheaf, as noted in `GuardedTopos`.
No interaction-net event order or guarded recursive domain equation is built.
-/
import TreeCalculus.CausalLob
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Closed.Types

namespace TreeCalculus.Causal

open CategoryTheory Opposite

universe u

/-- The named subobject classifier wrapper, with no well-foundedness assumption. -/
def causalClassifier (E : Type u) [Preorder E] :
    Subobject.Classifier (Eᵒᵖ ⥤ Type u) := CategoryTheory.Presheaf.classifier E

theorem causalHasClassifier (E : Type u) [Preorder E] :
    HasSubobjectClassifier (Eᵒᵖ ⥤ Type u) := inferInstance

/-- Cartesian closure in Mathlib's cartesian monoidal vocabulary. -/
noncomputable abbrev causalCartesianClosed (E : Type u) [Preorder E] :
    MonoidalClosed (Eᵒᵖ ⥤ Type u) := inferInstance

variable {E : Type u} [PartialOrder E]

/-- Package the strict part of a well-founded partial order for the core. -/
def orderTime (wf : WellFounded ((· < ·) : E → E → Prop)) : Time E where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  wf := wf

variable (wf : WellFounded ((· < ·) : E → E → Prop))

theorem orderTime_le {d e : E} : (orderTime wf).le d e ↔ d ≤ e := by
  constructor
  · rintro (h | h)
    · exact le_of_eq h
    · exact le_of_lt h
  · intro h
    exact h.eq_or_lt

/-- Convert a core presheaf to a Mathlib functor on the opposite order. -/
def toFunctor (X : Presheaf.{u,u} (orderTime wf)) : Eᵒᵖ ⥤ Type u where
  obj e := X.Obj e.unop
  map h := ↾fun x => X.res ((orderTime_le wf).mpr (leOfHom h.unop)) x
  map_id e := by
    ext x
    exact X.res_id e.unop x
  map_comp h k := by
    ext x
    exact (X.res_comp _ _ x).symm

/-- Convert an order presheaf to the core restriction-map interface. -/
def ofFunctor (X : Eᵒᵖ ⥤ Type u) : Presheaf.{u,u} (orderTime wf) where
  Obj e := X.obj (op e)
  res h := X.map (homOfLE ((orderTime_le wf).mp h)).op
  res_id e x := by
    have h : (homOfLE ((orderTime_le wf).mp ((orderTime wf).le_refl e))).op =
        𝟙 (op e) := Subsingleton.elim _ _
    rw [h, X.map_id]
    rfl
  res_comp h k x := by
    change (X.map _ ≫ X.map _) x = X.map _ x
    rw [← X.map_comp]
    rfl

/-- Natural transformations as core morphisms. -/
def ofNatTrans {X Y : Eᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    Presheaf.Hom (ofFunctor wf X) (ofFunctor wf Y) where
  app e := f.app (op e)
  natural h x := by
    exact (ConcreteCategory.congr_hom (f.naturality
      (homOfLE ((orderTime_le wf).mp h)).op) x).symm

/-- Core morphisms as natural transformations. -/
def toNatTrans {X Y : Presheaf.{u,u} (orderTime wf)} (f : Presheaf.Hom X Y) :
    toFunctor wf X ⟶ toFunctor wf Y where
  app e := ↾fun x => f.app e.unop x
  naturality _ _ h := by
    ext x
    exact (f.natural _ x).symm

/-- Restriction families are recovered, including their laws. -/
theorem ofFunctor_toFunctor (X : Presheaf.{u,u} (orderTime wf)) :
    ofFunctor wf (toFunctor wf X) = X := by
  cases X
  rfl

/-- The functor presentation is recovered on the nose. -/
theorem toFunctor_ofFunctor (X : Eᵒᵖ ⥤ Type u) :
    toFunctor wf (ofFunctor wf X) = X := by
  cases X
  rfl

/-- Fully faithful identification of the two morphism presentations. -/
def homEquiv (X Y : Presheaf.{u,u} (orderTime wf)) :
    Presheaf.Hom X Y ≃ (toFunctor wf X ⟶ toFunctor wf Y) where
  toFun := toNatTrans wf
  invFun f :=
    { app e := f.app (op e)
      natural h x := (ConcreteCategory.congr_hom
        (f.naturality (homOfLE ((orderTime_le wf).mp h)).op) x).symm }
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl

/-- Later as a Mathlib endofunctor; its maps act on each predecessor value. -/
def laterFunctor : (Eᵒᵖ ⥤ Type u) ⥤ (Eᵒᵖ ⥤ Type u) where
  obj X := toFunctor wf (ofFunctor wf X).later
  map f := toNatTrans wf (Presheaf.laterMap (ofNatTrans wf f))
  map_id X := by
    ext e x
    apply Presheaf.Matching.ext
    intro d hd
    rfl
  map_comp f g := by
    ext e x
    apply Presheaf.Matching.ext
    intro d hd
    rfl

/-- The next transformation into the compatible predecessor limit. -/
def nextNat : 𝟭 (Eᵒᵖ ⥤ Type u) ⟶ laterFunctor wf where
  app X :=
    { app e := ↾fun x => (Presheaf.next (ofFunctor wf X)).app e.unop x
      naturality _ _ h := by
        ext x
        exact ((Presheaf.next (ofFunctor wf X)).natural
          ((orderTime_le wf).mpr (leOfHom h.unop)) x).symm }
  naturality _ _ f := by
    ext e x
    apply Presheaf.Matching.ext
    intro d hd
    exact (ofNatTrans wf f).natural (Or.inr hd) x

theorem later_agrees (X : Eᵒᵖ ⥤ Type u) (e : E) :
    ((laterFunctor wf).obj X).obj (op e) =
      Presheaf.Matching (ofFunctor wf X) e := rfl

/-- An algebra for Mathlib later, read as a core later algebra. -/
def algebraCore {X : Eᵒᵖ ⥤ Type u} (f : (laterFunctor wf).obj X ⟶ X) :
    Presheaf.Hom (ofFunctor wf X).later (ofFunctor wf X) where
  app e := f.app (op e)
  natural h x := (ConcreteCategory.congr_hom
    (f.naturality (homOfLE ((orderTime_le wf).mp h)).op) x).symm

/-- Löb for the presheaf topos, using exactly the core's fixed-section equation. -/
theorem presheaf_lob {X : Eᵒᵖ ⥤ Type u} (f : (laterFunctor wf).obj X ⟶ X) :
    ∃ x : Presheaf.Section (ofFunctor wf X),
      Presheaf.Fixed (algebraCore wf f) x ∧
      ∀ y : Presheaf.Section (ofFunctor wf X),
        Presheaf.Fixed (algebraCore wf f) y → y = x :=
  Presheaf.lob (algebraCore wf f)

end TreeCalculus.Causal
