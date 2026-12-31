/-
# The partial-injection linear and ordinary combinatory algebras

**`TreeCalculus.Pinj.Lca.natGoI`** is the GoI situation on partial
injections with sum tensor, finite-path trace, countable-copy functor,
and reflexive object `Nat`. It supplies full functor coherence, all four
monoidal natural retraction pairs, and the three object retractions of
Abramsky--Haghverdi--Scott (2002), Definition 4.1 and Proposition 5.2;
also Haghverdi--Scott (2006), Definition 2 and Example 8.

**`app`** and **`promote`** are the endomorphism operations in AHS02
Proposition 4.2. **`app_B`**, **`app_C`**, **`app_I`**, **`app_K`**,
**`app_W`**, **`app_D`**, **`app_delta`**, and **`app_F`** prove all eight
equations of Definition 3.4, in that order. They hold for arbitrary
partial endomorphisms and any reflexive data. **`endomorphismLca`**
packages every equation; **`natLca`** is its natural-number instance.
The stronger affine law **`app_K_any`** remains available.

**`natCombinatoryAlgebra`** is the induced total ordinary combinatory
algebra, following AHS02 Theorem 3.7 and Definition 3.6. Its carrier is
all `Map Nat Nat`, and its application is `x ⋆ y = app natReflexive x
(promote natReflexive y)`. The algebra operation is total; individual
partial injections may still have partial domains. Theorem 3.7 retains
the whole carrier, rather than restricting it to the image of promotion.

Sources read on the web: AHS02, "Geometry of Interaction and linear
combinatory algebras" (doi:10.1017/S0960129502003730), Definitions 3.4,
3.6 and 4.1, Theorem 3.7, Propositions 4.2 and 5.2; Haghverdi--Scott,
"A categorical model for the geometry of interaction" (2006),
Definition 1, Definition 2 and Example 8.

Not proved here. The Int category and the general categorical theorem
of AHS02 Proposition 4.2 are not formalized; its explicit endomorphism
operations and equations are proved directly. A conversion to an existing
PCA interface, assemblies, realizability toposes, and comparison with the
tree PCA remain later work. No extra comonad or comonoid laws are asserted
for the exponential retractions; AHS02's GoI definition does not require them.
-/
import TreeCalculus.PinjLcaStandard
