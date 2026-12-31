/-
# The induced total ordinary combinatory algebra

**`standardAlgebra`** formalizes AHS02 Theorem 3.7: any LCA induces an
ordinary combinatory algebra on the same carrier by `x ⋆ y = x · !y`.
Its five distinguished elements are exactly the formulas preceding that
theorem; **`standardB_eq`** through **`standardW_eq`** prove Definition
3.6's equations. **`natCombinatoryAlgebra`** specializes this to the
partial-injection example of section 5, Proposition 5.2.

The operation is total on endomorphisms. An individual endomorphism may
be undefined at some natural numbers, but this does not make the algebra's
application partial. Theorem 3.7 retains the whole carrier and promotes
the argument; it does not restrict the carrier to the image of promotion.

Not proved here. A conversion to an existing PCA interface, combinatory
completeness for an external term syntax, assemblies, realizability
toposes, and comparisons with tree application are not formalized.
-/
import TreeCalculus.PinjLcaAlgebra

namespace TreeCalculus.Pinj.Lca

universe u
variable {A : Type u}

/-- AHS02 Definition 3.6: a total ordinary combinatory algebra, in BCIKW form. -/
structure StandardCombinatoryAlgebra (A : Type u) where
  apply : A → A → A
  B : A
  C : A
  I : A
  K : A
  W : A
  B_eq : ∀ x y z, apply (apply (apply B x) y) z = apply x (apply y z)
  C_eq : ∀ x y z, apply (apply (apply C x) y) z = apply (apply x z) y
  I_eq : ∀ x, apply I x = x
  K_eq : ∀ x y, apply (apply K x) y = x
  W_eq : ∀ x y, apply (apply W x) y = apply (apply x y) y

namespace LinearCombinatoryAlgebra

variable (l : LinearCombinatoryAlgebra A)

/-- The application of AHS02 Theorem 3.7 on the unchanged carrier. -/
def standardApp (x y : A) : A := l.apply x (l.bang y)

/-- The auxiliary D' immediately preceding AHS02 Theorem 3.7. -/
def derelictArgument : A :=
  l.apply (l.apply l.C (l.apply (l.apply l.B l.B) l.I))
    (l.apply (l.apply l.B l.D) l.I)

/-- D' removes the promotion from the next argument. -/
theorem derelictArgument_eq (x y : A) :
    l.apply (l.apply l.derelictArgument x) (l.bang y) = l.apply x y := by
  simp only [derelictArgument, l.C_eq, l.B_eq, l.I_eq, l.D_eq]

/-- The ordinary B formula displayed before AHS02 Theorem 3.7. -/
def standardB : A :=
  l.apply
    (l.apply l.C
      (l.apply (l.apply l.B (l.apply (l.apply l.B l.B) l.B))
        (l.apply l.derelictArgument l.I)))
    (l.apply (l.apply l.C (l.apply (l.apply l.B l.B) l.F)) l.delta)

/-- Ordinary exchange. -/
def standardC : A := l.apply l.derelictArgument l.C
/-- Ordinary identity. -/
def standardI : A := l.apply l.derelictArgument l.I
/-- Ordinary weakening. -/
def standardK : A := l.apply l.derelictArgument l.K
/-- Ordinary contraction. -/
def standardW : A := l.apply l.derelictArgument l.W

/-- Composition for the promoted-argument application. -/
theorem standardB_eq (x y z : A) :
    l.standardApp (l.standardApp (l.standardApp l.standardB x) y) z =
      l.standardApp x (l.standardApp y z) := by
  simp only [standardApp, standardB, l.C_eq, l.B_eq, derelictArgument_eq,
    l.I_eq, l.delta_eq, l.F_eq]

/-- Exchange for the promoted-argument application. -/
theorem standardC_eq (x y z : A) :
    l.standardApp (l.standardApp (l.standardApp l.standardC x) y) z =
      l.standardApp (l.standardApp x z) y := by
  simp only [standardApp, standardC, derelictArgument_eq, l.C_eq]

/-- Identity for the promoted-argument application. -/
theorem standardI_eq (x : A) : l.standardApp l.standardI x = x := by
  simp only [standardApp, standardI, derelictArgument_eq, l.I_eq]

/-- Weakening for the promoted-argument application. -/
theorem standardK_eq (x y : A) :
    l.standardApp (l.standardApp l.standardK x) y = x := by
  simp only [standardApp, standardK, derelictArgument_eq, l.K_eq]

/-- Contraction for the promoted-argument application. -/
theorem standardW_eq (x y : A) :
    l.standardApp (l.standardApp l.standardW x) y =
      l.standardApp (l.standardApp x y) y := by
  simp only [standardApp, standardW, derelictArgument_eq, l.W_eq]

/-- AHS02 Theorem 3.7 with all five Definition 3.6 equations proved. -/
def standardAlgebra : StandardCombinatoryAlgebra A where
  apply := l.standardApp
  B := l.standardB
  C := l.standardC
  I := l.standardI
  K := l.standardK
  W := l.standardW
  B_eq := l.standardB_eq
  C_eq := l.standardC_eq
  I_eq := l.standardI_eq
  K_eq := l.standardK_eq
  W_eq := l.standardW_eq

end LinearCombinatoryAlgebra

/-- The total ordinary combinatory algebra induced by the Nat PInj LCA. -/
def natCombinatoryAlgebra : StandardCombinatoryAlgebra (Map Nat Nat) := natLca.standardAlgebra

end TreeCalculus.Pinj.Lca
