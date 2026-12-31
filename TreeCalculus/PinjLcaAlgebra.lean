/-
# The linear combinatory algebra of partial-injection endomorphisms

**`LinearCombinatoryAlgebra`** records all eight equations of AHS02
Definition 3.4. **`endomorphismLca`** supplies every field from the
explicit wiring proofs, for any reflexive data; **`natLca`** instantiates
it with the PInj GoI situation of Proposition 5.2. Its binary application
is a total operation on maps, although each map can have partial domain.

Not proved here. The general Int-category proof of Proposition 4.2 is
not formalized. Comparison with the tree PCA, and any realizability or
topos equivalence, are not asserted.
-/
import TreeCalculus.PinjLcaComposition

namespace TreeCalculus.Pinj.Lca

universe u

/-- Exactly the eight distinguished elements and equations of AHS02
Definition 3.4, with total algebra application. -/
structure LinearCombinatoryAlgebra (A : Type u) where
  apply : A → A → A
  bang : A → A
  B : A
  C : A
  I : A
  K : A
  W : A
  D : A
  delta : A
  F : A
  B_eq : ∀ x y z, apply (apply (apply B x) y) z = apply x (apply y z)
  C_eq : ∀ x y z, apply (apply (apply C x) y) z = apply (apply x z) y
  I_eq : ∀ x, apply I x = x
  K_eq : ∀ x y, apply (apply K x) (bang y) = x
  W_eq : ∀ x y, apply (apply W x) (bang y) = apply (apply x (bang y)) (bang y)
  D_eq : ∀ x, apply D (bang x) = x
  delta_eq : ∀ x, apply delta (bang x) = bang (bang x)
  F_eq : ∀ x y, apply (apply F (bang x)) (bang y) = bang (apply x y)

/-- Explicit endomorphism instance: all eight equations have proofs. -/
def endomorphismLca {U : Type u} (r : ReflexiveData U (bangObj U)) :
    LinearCombinatoryAlgebra (Map U U) where
  apply := app r
  bang := promote r
  B := combB r
  C := combC r
  I := combI r
  K := combK r
  W := combW r
  D := combD r
  delta := combDelta r
  F := combF r
  B_eq := app_B r
  C_eq := app_C r
  I_eq := app_I r
  K_eq := app_K r
  W_eq := app_W r
  D_eq := app_D r
  delta_eq := app_delta r
  F_eq := app_F r

/-- AHS02 Proposition 5.2's partial-injection situation, with all eight
endomorphism equations as required by Proposition 4.2(ii). -/
def natLca : LinearCombinatoryAlgebra (Map Nat Nat) := endomorphismLca natGoI.reflexive

end TreeCalculus.Pinj.Lca
