import TreeCalculus.Further

namespace TreeCalculus

universe u v

/-! ## The topos as a category with equations

Morphisms are functional relations taken up to equivalence. With the
quotient taken, the category laws hold as equations, which is the form a
library of category theory expects. -/

namespace Tree
namespace RObj

instance frelSetoid (X Y : RObj) : Setoid (FRel X Y) where
  r := FRel.Equiv
  iseqv := ⟨FRel.Equiv.refl, FRel.Equiv.symm, FRel.Equiv.trans⟩

/-- A morphism of the topos: a functional relation up to equivalence. -/
def Mor (X Y : RObj) : Type := Quotient (frelSetoid X Y)

/-- The morphism presented by a functional relation. -/
def Mor.of {X Y : RObj} (F : FRel X Y) : Mor X Y := Quotient.mk _ F

theorem Mor.sound {X Y : RObj} {F G : FRel X Y} (h : F.Equiv G) : Mor.of F = Mor.of G :=
  Quotient.sound h

theorem Mor.exact {X Y : RObj} {F G : FRel X Y} (h : Mor.of F = Mor.of G) : F.Equiv G :=
  Quotient.exact h

def Mor.id (X : RObj) : Mor X X := Mor.of (idRel X)

/-- Composition in diagrammatic order: first `f`, then `g`. -/
def Mor.comp {X Y Z : RObj} (f : Mor X Y) (g : Mor Y Z) : Mor X Z :=
  Quotient.liftOn₂ f g (fun F G => Mor.of (RObj.comp G F))
    (fun _ _ _ _ hF hG => Mor.sound (comp_congr hF hG))

theorem Mor.id_comp {X Y : RObj} (f : Mor X Y) : Mor.comp (Mor.id X) f = f :=
  Quotient.inductionOn f fun F => Mor.sound (RObj.comp_id F)

theorem Mor.comp_id {X Y : RObj} (f : Mor X Y) : Mor.comp f (Mor.id Y) = f :=
  Quotient.inductionOn f fun F => Mor.sound (RObj.id_comp F)

theorem Mor.assoc {W X Y Z : RObj} (f : Mor W X) (g : Mor X Y) (h : Mor Y Z) :
    Mor.comp (Mor.comp f g) h = Mor.comp f (Mor.comp g h) :=
  Quotient.inductionOn₃ f g h fun F G H => Mor.sound (comp_assoc H G F).symm

/-- The terminal object: there is exactly one morphism into `one`. -/
theorem Mor.toOne_unique {X : RObj} (f g : Mor X one) : f = g :=
  Quotient.inductionOn₂ f g fun F G =>
    Mor.sound ((RObj.toOne_unique F).trans (RObj.toOne_unique G).symm)

end RObj
end Tree


end TreeCalculus
