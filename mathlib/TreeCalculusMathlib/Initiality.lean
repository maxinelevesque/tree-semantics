import TreeCalculusMathlib.Category

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Bridge

universe u

/-- Tree algebras and their structure-preserving maps. -/
structure TreeAlgCat where
  carrier : Type u
  algebra : TreeAlgebra carrier

attribute [instance] TreeAlgCat.algebra

namespace TreeAlgCat

@[ext] theorem hom_ext {A B : TreeAlgCat.{u}} {f g : TreeHom A.carrier B.carrier}
    (h : f.fn = g.fn) : f = g := by
  cases f
  cases g
  cases h
  rfl

def identity (A : TreeAlgCat.{u}) : TreeHom A.carrier A.carrier :=
  ⟨id, rfl, fun _ _ => rfl⟩

def compose {A B C : TreeAlgCat.{u}} (f : TreeHom A.carrier B.carrier)
    (g : TreeHom B.carrier C.carrier) : TreeHom A.carrier C.carrier where
  fn := g.fn ∘ f.fn
  map_node := by rw [Function.comp_apply, f.map_node, g.map_node]
  map_app a b := by rw [Function.comp_apply, f.map_app, g.map_app]; rfl

instance : Category TreeAlgCat.{u} where
  Hom A B := TreeHom A.carrier B.carrier
  id := identity
  comp := compose
  id_comp _ := hom_ext rfl
  comp_id _ := hom_ext rfl
  assoc _ _ _ := hom_ext rfl

/-- The free tree algebra on a type of generators. -/
def free (α : Type u) : TreeAlgCat.{u} := ⟨Tm.TermModel α, inferInstance⟩

/-- Assignment of generators is equivalent to a categorical morphism from the free algebra. -/
def freeHomEquiv (α : Type u) (A : TreeAlgCat.{u}) :
    (free α ⟶ A) ≃ (α → A.carrier) where
  toFun h x := h.fn ((Tm.convTheory α).cls (Tm.V x))
  invFun ρ := Tm.liftHom ρ
  left_inv h := by
    apply hom_ext (A := free α) (B := A)
    exact (funext (Tm.lift_unique _ h (fun _ => rfl))).symm
  right_inv _ := rfl

/-- The closed term model, allowing the ambient universe to be arbitrary. -/
def closed : TreeAlgCat.{u} := free PEmpty.{u + 1}

/-- Initiality as Mathlib's categorical universal property. -/
def closedIsInitial : IsInitial (closed : TreeAlgCat.{u}) :=
  IsInitial.ofUniqueHom (fun _A => Tm.liftHom (fun x => nomatch x)) fun _A h => by
    apply hom_ext
    exact funext (Tm.lift_unique (fun x => nomatch x) h (fun x => nomatch x))

/-- The handoff's particular `TermModel Empty` is also an initial object. -/
def termModelIsInitial : IsInitial (free Empty) :=
  IsInitial.ofUniqueHom (fun _A => Tm.liftHom (fun x => nomatch x)) fun _A h =>
    hom_ext (Tm.termModel_initial h (Tm.liftHom (fun x => nomatch x)))

end TreeAlgCat
end TreeCalculus.Bridge
