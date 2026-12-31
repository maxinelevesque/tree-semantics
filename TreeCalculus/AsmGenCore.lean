/-
# Assemblies over a partial combinatory algebra

`Asm P` consists of a carrier and a nonempty set of `P`-realizers for each
element. `Tracks` is uniform tracking by one element of the PCA, and `Hom`
keeps the underlying function and the proposition that a tracker exists.
**`Hom.ext`** identifies morphisms with equal underlying functions.
**`comp_assoc`**, `comp_id`, and `id_comp` give the category laws; trackers
for identity and composition come from the PCA's `k` and `s` combinators.
`one` and **`toOne_unique`** give a terminal assembly.

`Functor`, `NatTrans`, `NatIso`, and `Equivalence` express the categorical
comparison data concretely, without a category library. An equivalence
contains two functors and natural isomorphisms between their composites
and the identities; no choice of an adjoint-equivalence structure is made.

Not proved here. Binary products, other finite limits, exponentials,
general realizability toposes, and geometric morphisms are not constructed.
-/
import TreeCalculus.PcaK1More

namespace TreeCalculus.AsmGen

/-- An assembly over `P`: every point has at least one realizer. -/
structure Asm (P : Pk1Pca) where
  carrier : Type
  real : carrier → P.A → Prop
  inhab : ∀ x, ∃ a, real x a

/-- A single PCA element tracks the function on all realizers. -/
def Tracks {P : Pk1Pca} (X Y : Asm P) (e : P.A)
    (f : X.carrier → Y.carrier) : Prop :=
  ∀ x a, X.real x a → ∃ b, P.app e a b ∧ Y.real (f x) b

/-- A morphism remembers a function, with tracking as a proposition. -/
structure Hom {P : Pk1Pca} (X Y : Asm P) where
  fn : X.carrier → Y.carrier
  tracked : ∃ e, Tracks X Y e fn

/-- Equality of functions suffices for equality of assembly morphisms. -/
theorem Hom.ext {P : Pk1Pca} {X Y : Asm P} {f g : Hom X Y}
    (h : f.fn = g.fn) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity function is tracked by `s k k`. -/
def id {P : Pk1Pca} (X : Asm P) : Hom X X :=
  ⟨fun x => x, P.iE, fun _ a ha => ⟨a, P.iE_app a, ha⟩⟩

/-- Composition uses the unary composition realizer built by abstraction. -/
def comp {P : Pk1Pca} {X Y Z : Asm P} (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨fun x => g.fn (f.fn x), by
    obtain ⟨a, ha⟩ := f.tracked
    obtain ⟨b, hb⟩ := g.tracked
    obtain ⟨c, hc⟩ := pk2ComposeRealizers P b a
    refine ⟨c, fun x u hu => ?_⟩
    obtain ⟨v, huv, hv⟩ := ha x u hu
    obtain ⟨w, hvw, hw⟩ := hb (f.fn x) v hv
    exact ⟨w, hc u v w huv hvw, hw⟩⟩

/-- Right identity, independent of the chosen tracker. -/
theorem comp_id {P : Pk1Pca} {X Y : Asm P} (f : Hom X Y) :
    comp f (id X) = f := rfl

/-- Left identity, independent of the chosen tracker. -/
theorem id_comp {P : Pk1Pca} {X Y : Asm P} (f : Hom X Y) :
    comp (id Y) f = f := rfl

/-- Associativity holds by equality of the underlying functions. -/
theorem comp_assoc {P : Pk1Pca} {W X Y Z : Asm P}
    (h : Hom Y Z) (g : Hom X Y) (f : Hom W X) :
    comp (comp h g) f = comp h (comp g f) := rfl

/-- The terminal assembly has one point, realized by `k`. -/
def one (P : Pk1Pca) : Asm P :=
  ⟨Unit, fun _ a => a = P.k, fun _ => ⟨P.k, rfl⟩⟩

/-- The unique function to the terminal assembly is tracked by `k k`. -/
def toOne {P : Pk1Pca} (X : Asm P) : Hom X (one P) :=
  ⟨fun _ => (), P.kv P.k, fun _ a _ => ⟨P.k, P.kv_app2 P.k a, rfl⟩⟩

/-- All maps to the terminal assembly are equal. -/
theorem toOne_unique {P : Pk1Pca} {X : Asm P} (f g : Hom X (one P)) : f = g :=
  Hom.ext (funext fun _ => rfl)

/-- A concrete functor between categories of assemblies. -/
structure Functor (P Q : Pk1Pca) where
  obj : Asm P → Asm Q
  map : {X Y : Asm P} → Hom X Y → Hom (obj X) (obj Y)
  map_id : ∀ X, map (id X) = id (obj X)
  map_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    map (comp g f) = comp (map g) (map f)

namespace Functor

/-- The identity functor. -/
def identity (P : Pk1Pca) : Functor P P where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Functor composition, in execution order: first `F`, then `G`. -/
def comp {P Q R : Pk1Pca} (F : Functor P Q) (G : Functor Q R) : Functor P R where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := by
    intro X
    rw [F.map_id, G.map_id]
  map_comp := by
    intro X Y Z g f
    rw [F.map_comp, G.map_comp]

end Functor

/-- A natural transformation, with its naturality square on every morphism. -/
structure NatTrans {P Q : Pk1Pca} (F G : Functor P Q) where
  app : ∀ X, Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : Hom X Y),
    comp (G.map f) (app X) = comp (app Y) (F.map f)

/-- A natural isomorphism includes naturality in both directions. -/
structure NatIso {P Q : Pk1Pca} (F G : Functor P Q) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom : ∀ X, comp (inv.app X) (hom.app X) = id (F.obj X)
  hom_inv : ∀ X, comp (hom.app X) (inv.app X) = id (G.obj X)

/-- Reverse a natural isomorphism. -/
def NatIso.symm {P Q : Pk1Pca} {F G : Functor P Q} (e : NatIso F G) : NatIso G F :=
  ⟨e.inv, e.hom, e.hom_inv, e.inv_hom⟩

/-- An equivalence: two functors whose composites are naturally identities. -/
structure Equivalence (P Q : Pk1Pca) where
  forward : Functor P Q
  backward : Functor Q P
  unit : NatIso (Functor.identity P) (Functor.comp forward backward)
  counit : NatIso (Functor.comp backward forward) (Functor.identity Q)

end TreeCalculus.AsmGen
