/-
# The total GoI algebra as a weak partial combinatory algebra

**`standardS_eq`** derives the S equation from B, C, and W, with
`S = B (B W) (B B C)`. **`standardPca`** packages any total BCIKW algebra
as a `Pk1Pca`. **`pk1Goi`** specializes this construction to the committed
`natCombinatoryAlgebra` on all partial injections of naturals.
**`pk1Goi_total`** and **`pk1Goi_nontrivial`** prove totality of algebra
application and distinguish the empty map from the identity map.

Prior work. The promoted-argument algebra is Abramsky--Haghverdi--Scott,
Geometry of Interaction and linear combinatory algebras (2002), Definition
3.6, Theorem 3.7, and section 5, Proposition 5.2,
https://doi.org/10.1017/S0960129502003730. Its equations are already proved
in `PinjLcaStandard`; this module supplies the SK interface. Totality makes
the later non-equivalence argument cheap; it is not a new GoI separation
technique. A map's partial domain does not make algebra application partial.

Not proved here. No operational interpretation of arbitrary partial
injections, applicative retract, comparison of assemblies, or theorem
about full realizability toposes is established in this module.
-/
import TreeCalculus.PinjLcaStandard
import TreeCalculus.PcaK1

namespace TreeCalculus.Goi

/-- S expressed in the ordinary BCIKW application. -/
def standardS {A : Type} (l : Pinj.Lca.StandardCombinatoryAlgebra A) : A :=
  l.apply (l.apply l.B (l.apply l.B l.W)) (l.apply (l.apply l.B l.B) l.C)

/-- The BCIKW expression for S satisfies its usual equation. -/
theorem standardS_eq {A : Type} (l : Pinj.Lca.StandardCombinatoryAlgebra A)
    (x y z : A) :
    l.apply (l.apply (l.apply (standardS l) x) y) z =
      l.apply (l.apply x z) (l.apply y z) := by
  simp only [standardS, l.B_eq, l.W_eq, l.C_eq]

/-- A total BCIKW algebra, viewed through the weak PCA interface. -/
def standardPca {A : Type} (l : Pinj.Lca.StandardCombinatoryAlgebra A) : Pk1Pca where
  A := A
  app a b c := l.apply a b = c
  det h h' := h.symm.trans h'
  k := l.K
  s := standardS l
  k_ax a b := ⟨l.apply l.K a, rfl, l.K_eq a b⟩
  s_ax a b := ⟨l.apply (standardS l) a, l.apply (l.apply (standardS l) a) b,
    rfl, rfl, by
      intro c ac bc r hac hbc hr
      change l.apply (l.apply (l.apply (standardS l) a) b) c = r
      rw [standardS_eq, hac, hbc, hr]⟩

/-- GoI's ordinary application is `x · !y`, on the whole map carrier. -/
def pk1Goi : Pk1Pca := standardPca Pinj.Lca.natCombinatoryAlgebra

/-- Algebra application is total even for maps with a partial domain. -/
theorem pk1Goi_total (a b : pk1Goi.A) : ∃ c, pk1Goi.app a b c :=
  ⟨Pinj.Lca.natCombinatoryAlgebra.apply a b, rfl⟩

/-- The nowhere-defined partial injection, used only to witness nontriviality. -/
def emptyMap : Pinj.Map Nat Nat where
  rel _ _ := False
  functional h := False.elim h
  injective h := False.elim h

/-- The empty graph and the identity graph are distinct algebra elements. -/
theorem emptyMap_ne_id : emptyMap ≠ Pinj.id Nat := by
  intro h
  have hi : (Pinj.id Nat).rel 0 0 := rfl
  rw [← h] at hi
  exact hi

/-- The GoI PCA contains two distinct partial injections. -/
theorem pk1Goi_nontrivial : ∃ a b : pk1Goi.A, a ≠ b :=
  ⟨emptyMap, Pinj.id Nat, emptyMap_ne_id⟩

end TreeCalculus.Goi
