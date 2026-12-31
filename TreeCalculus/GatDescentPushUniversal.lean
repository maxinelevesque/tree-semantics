/-
N3 push, workstream B: the chart-relative universal property of typed
unary gluing.

The accepted `r15DescGlue_uniqueIso` and its family analogue construct a
canonical comparison relative to supplied chart maps; their types assert no
uniqueness. This module exports:

* the chart squares of the canonical comparison;
* uniqueness among all homomorphisms satisfying those same squares, stated
  with an explicit `n3pExistsUnique` (core Lean has no `∃!`);
* identities/composition for homomorphisms and restriction, an independent
  structure of compatible local homomorphisms (`n3pDescMor`), and the laws
  making gluing and restriction functorial on them; the unit is the identity
  on the nose and the counit components are isomorphisms, natural in the
  descent morphism;
* family comparison and chart-relative uniqueness, without assuming the
  cocycle (it follows from the commuting realization);
* base-chart independence up to the specified coherent isomorphism
  `e b b'`, with a Boolean control where the two glued raw algebras differ;
* a nontrivial-automorphism control: unconstrained uniqueness of
  isomorphisms is false.

These are the components of a scoped category equivalence between two-chart
descent data and global algebras over the glued signature. They are not
packaged as a Mathlib `Equivalence`, and no claim is made about arbitrary
intersection diagrams, dependent sorts, or sites.
-/
import TreeCalculus.GatDescent15Examples

namespace TreeCalculus.Gat

universe u uO uL uR uX uY uZ uI uP

/-- Unique existence, in the form used by Mathlib's `ExistsUnique`. -/
def n3pExistsUnique {α : Sort u} (p : α → Prop) : Prop := ∃ x, p x ∧ ∀ y, p y → y = x

/-! ## Homomorphisms: identities, composition, restriction, extensionality -/

section homs

def n3pHom_id {Q : Type _} {X : Type _} (A : r15DescAlg Q X) : r15DescHom A A where
  toFun := id
  map_op := fun _ _ => rfl

def n3pHom_comp {Q : Type _} {X : Type _} {Y : Type _} {Z : Type _}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} {C : r15DescAlg Q Z}
    (f : r15DescHom A B) (g : r15DescHom B C) : r15DescHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_op := by intro o x; rw [f.map_op, g.map_op]

def n3pHom_restrict {Q : Type _} {Q' : Type _} {X : Type _} {Y : Type _}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} (p : Q' → Q) (h : r15DescHom A B) :
    r15DescHom (r15DescRestrict p A) (r15DescRestrict p B) where
  toFun := h.toFun
  map_op := fun q x => h.map_op (p q) x

theorem n3pHom_ext {Q : Type _} {X : Type _} {Y : Type _}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} (f g : r15DescHom A B)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf => cases g with
    | mk g hg =>
      have : f = g := funext h
      subst this
      rfl

/-- An isomorphism is determined by its forward function. -/
theorem n3pIso_ext {Q : Type _} {X : Type _} {Y : Type _}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} (e e' : r15DescIso A B)
    (h : ∀ x, e.toFun x = e'.toFun x) : e = e' := by
  obtain ⟨⟨f, hf⟩, g, hl, hr⟩ := e
  obtain ⟨⟨f', hf'⟩, g', hl', hr'⟩ := e'
  have hff : f = f' := funext h
  subst hff
  have hgg : g = g' := by
    funext y
    have hy := hl' (g y)
    rw [hr y] at hy
    exact hy.symm
  subst hgg
  rfl

theorem n3pRestrict_id {Q : Type _} {Q' : Type _} {X : Type _} (p : Q' → Q)
    (A : r15DescAlg Q X) :
    n3pHom_restrict p (n3pHom_id A) = n3pHom_id (r15DescRestrict p A) :=
  n3pHom_ext _ _ (fun _ => rfl)

theorem n3pRestrict_comp {Q : Type _} {Q' : Type _} {X : Type _} {Y : Type _} {Z : Type _}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} {C : r15DescAlg Q Z}
    (p : Q' → Q) (f : r15DescHom A B) (g : r15DescHom B C) :
    n3pHom_restrict p (n3pHom_comp f g) =
      n3pHom_comp (n3pHom_restrict p f) (n3pHom_restrict p g) :=
  n3pHom_ext _ _ (fun _ => rfl)

end homs

/-! ## Two charts: squares and chart-relative uniqueness -/

section twoChart

variable {O : Type uO} {L : Type uL} {R : Type uR} {X : Type uX} {Y : Type uY} {Z : Type uZ}

/-- Left square: the canonical comparison followed by the (on-the-nose) left
chart of the glue is the given left chart map. -/
theorem n3pGlue_cmp_left (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B)
    (comm : ∀ z, e.toFun (a.toFun z) = b.toFun z) (z : Z) :
    (r15DescGlue_uniqueIso A B e C a b comm).toFun z = a.toFun z := rfl

/-- Right square: the canonical comparison followed by the inverse of the
constructed right descent map `r15DescGlue_right` is the given right chart. -/
theorem n3pGlue_cmp_right (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B)
    (comm : ∀ z, e.toFun (a.toFun z) = b.toFun z) (z : Z) :
    (r15DescGlue_right A B e).invFun ((r15DescGlue_uniqueIso A B e C a b comm).toFun z) =
      b.toFun z := comm z

/-- The two chart squares for a candidate comparison function. -/
def n3pGlueSquares {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    {C : r15DescAlg (Sum O (Sum L R)) Z}
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B) (φ : Z → X) : Prop :=
  (∀ z, φ z = a.toFun z) ∧ ∀ z, e.toFun (φ z) = b.toFun z

/-- **Chart-relative uniqueness (homomorphisms).** Among all homomorphisms
`C → glue` satisfying both chart squares there is exactly one. -/
theorem n3pGlue_unique_hom (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B)
    (comm : ∀ z, e.toFun (a.toFun z) = b.toFun z) :
    n3pExistsUnique (fun φ : r15DescHom C (r15DescGlue A B e) =>
      n3pGlueSquares e a b φ.toFun) :=
  ⟨(r15DescGlue_uniqueIso A B e C a b comm).tor15DescHom, ⟨fun _ => rfl, comm⟩,
    fun _ψ hψ => n3pHom_ext _ _ (fun z => (And.left hψ) z)⟩

/-- **Chart-relative uniqueness (isomorphisms).** -/
theorem n3pGlue_unique_iso (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B)
    (comm : ∀ z, e.toFun (a.toFun z) = b.toFun z) :
    n3pExistsUnique (fun φ : r15DescIso C (r15DescGlue A B e) =>
      n3pGlueSquares e a b φ.toFun) :=
  ⟨r15DescGlue_uniqueIso A B e C a b comm, ⟨fun _ => rfl, comm⟩,
    fun _ψ hψ => n3pIso_ext _ _ (fun z => (And.left hψ) z)⟩

/-- The squares are not vacuous: a candidate violating the left square is
excluded even when it satisfies the right one up to the overlap. -/
theorem n3pGlueSquares_left_needed {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    {C : r15DescAlg (Sum O (Sum L R)) Z}
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B) (φ : Z → X) (z : Z)
    (h : φ z ≠ a.toFun z) : ¬ n3pGlueSquares e a b φ :=
  fun hs => h ((And.left hs) z)

/-! ### Compatible local homomorphisms and functoriality -/

/-- A morphism of two-chart descent data, defined independently of gluing:
local homomorphisms commuting with the overlap isomorphisms. -/
structure n3pDescMor {X' : Type _} {Y' : Type _}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B')) where
  left : r15DescHom A A'
  right : r15DescHom B B'
  comm : ∀ x, e'.toFun (left.toFun x) = right.toFun (e.toFun x)

def n3pDescMor_id {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    n3pDescMor e e where
  left := n3pHom_id A
  right := n3pHom_id B
  comm := fun _ => rfl

def n3pDescMor_comp {X' : Type _} {Y' : Type _} {X'' : Type _} {Y'' : Type _}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    {A'' : r15DescAlg (Sum O L) X''} {B'' : r15DescAlg (Sum O R) Y''}
    {e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)}
    {e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B')}
    {e'' : r15DescIso (r15DescRestrict Sum.inl A'') (r15DescRestrict Sum.inl B'')}
    (m : n3pDescMor e e') (m' : n3pDescMor e' e'') : n3pDescMor e e'' where
  left := n3pHom_comp m.left m'.left
  right := n3pHom_comp m.right m'.right
  comm := fun x => (m'.comm (m.left.toFun x)).trans (congrArg m'.right.toFun (m.comm x))

/-- Gluing on morphisms of descent data (the accepted `r15DescGlue_hom`). -/
def n3pGlueMor {X' : Type _} {Y' : Type _}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    {e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)}
    {e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B')}
    (m : n3pDescMor e e') : r15DescHom (r15DescGlue A B e) (r15DescGlue A' B' e') :=
  r15DescGlue_hom e e' m.left m.right m.comm

theorem n3pGlueMor_id {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    n3pGlueMor (n3pDescMor_id e) = n3pHom_id (r15DescGlue A B e) :=
  n3pHom_ext _ _ (fun _ => rfl)

theorem n3pGlueMor_comp {X' : Type _} {Y' : Type _} {X'' : Type _} {Y'' : Type _}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    {A'' : r15DescAlg (Sum O L) X''} {B'' : r15DescAlg (Sum O R) Y''}
    {e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)}
    {e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B')}
    {e'' : r15DescIso (r15DescRestrict Sum.inl A'') (r15DescRestrict Sum.inl B'')}
    (m : n3pDescMor e e') (m' : n3pDescMor e' e'') :
    n3pGlueMor (n3pDescMor_comp m m') = n3pHom_comp (n3pGlueMor m) (n3pGlueMor m') :=
  n3pHom_ext _ _ (fun _ => rfl)

/-- Restriction of a global homomorphism is a morphism of the restricted
descent data, whose overlap isomorphisms are identities. -/
def n3pRestrictMor {Z' : Type _}
    {C : r15DescAlg (Sum O (Sum L R)) Z} {C' : r15DescAlg (Sum O (Sum L R)) Z'}
    (h : r15DescHom C C') :
    n3pDescMor (A := r15DescRestrict r15DescLeft C) (B := r15DescRestrict r15DescRight C)
      (A' := r15DescRestrict r15DescLeft C') (B' := r15DescRestrict r15DescRight C')
      (r15DescIso_refl (r15DescRestrict Sum.inl (r15DescRestrict r15DescLeft C)))
      (r15DescIso_refl (r15DescRestrict Sum.inl (r15DescRestrict r15DescLeft C'))) where
  left := n3pHom_restrict r15DescLeft h
  right := n3pHom_restrict r15DescRight h
  comm := fun _ => rfl

theorem n3pRestrictMor_id (C : r15DescAlg (Sum O (Sum L R)) Z) :
    (n3pRestrictMor (n3pHom_id C)).left = n3pHom_id (r15DescRestrict r15DescLeft C) ∧
      (n3pRestrictMor (n3pHom_id C)).right = n3pHom_id (r15DescRestrict r15DescRight C) :=
  ⟨n3pHom_ext _ _ (fun _ => rfl), n3pHom_ext _ _ (fun _ => rfl)⟩

/-- Unit on morphisms: gluing the restriction of `h` is `h`. (On objects the
accepted `r15DescGlue_restrict` is an equality.) -/
theorem n3pGlue_restrictMor {Z' : Type _}
    {C : r15DescAlg (Sum O (Sum L R)) Z} {C' : r15DescAlg (Sum O (Sum L R)) Z'}
    (h : r15DescHom C C') (z : Z) : (n3pGlueMor (n3pRestrictMor h)).toFun z = h.toFun z := rfl

/-- Counit, left component: the identity function is a homomorphism from the
given left chart to the left restriction of the glue. -/
def n3pCounitLeft (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    r15DescIso A (r15DescRestrict r15DescLeft (r15DescGlue A B e)) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_op := by
    intro p x
    cases p <;> rfl

/-- The counit components form a morphism of descent data from `(A,B,e)` to
the restriction of its glue, with identity overlap. -/
def n3pCounit (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    n3pDescMor (A' := r15DescRestrict r15DescLeft (r15DescGlue A B e))
      (B' := r15DescRestrict r15DescRight (r15DescGlue A B e)) e
      (r15DescIso_refl
        (r15DescRestrict Sum.inl (r15DescRestrict r15DescLeft (r15DescGlue A B e)))) where
  left := (n3pCounitLeft A B e).tor15DescHom
  right := (r15DescGlue_right A B e).tor15DescHom
  comm := fun x => (e.left_inv x).symm

/-- Naturality of the right counit component in the descent morphism. -/
theorem n3pCounit_natural {X' : Type _} {Y' : Type _}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    {e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)}
    {e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B')}
    (m : n3pDescMor e e') (y : Y) :
    (r15DescGlue_right A' B' e').toFun (m.right.toFun y) =
      (n3pGlueMor m).toFun ((r15DescGlue_right A B e).toFun y) := by
  show e'.invFun (m.right.toFun y) = m.left.toFun (e.invFun y)
  have h := congrArg e'.invFun (m.comm (e.invFun y))
  simpa only [e'.left_inv, e.right_inv] using h.symm

end twoChart

/-! ## Families: comparison, uniqueness and base independence -/

section family

variable {I : Type uI} {O : Type uO} {P : I → Type uP} {X : I → Type uX}

/-- Comparison from any commuting realization by chart isomorphisms. -/
def n3pFamily_compare {Z : Type _} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (C : r15DescAlg (Sum O (Sigma P)) Z)
    (d : ∀ i, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (A i))
    (comm : ∀ i j z, (e i j).toFun ((d i).toFun z) = (d j).toFun z) :
    r15DescIso C (r15DescFamilyGlue A base e) where
  toFun := (d base).toFun
  invFun := (d base).invFun
  left_inv := (d base).left_inv
  right_inv := (d base).right_inv
  map_op := by
    intro o z
    cases o with
    | inl o => exact (d base).map_op (.inl o) z
    | inr p =>
      obtain ⟨i, p⟩ := p
      apply r15DescIso_injective (e base i)
      change (e base i).toFun ((d base).toFun (C.op (.inr ⟨i, p⟩) z)) =
        (e base i).toFun ((e base i).invFun
          ((A i).op (.inr p) ((e base i).toFun ((d base).toFun z))))
      rw [(e base i).right_inv, comm base i, comm base i]
      exact (d i).map_op (.inr p) z

/-- Chart squares of the family comparison. -/
theorem n3pFamily_compare_square {Z : Type _} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (C : r15DescAlg (Sum O (Sigma P)) Z)
    (d : ∀ i, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (A i))
    (comm : ∀ i j z, (e i j).toFun ((d i).toFun z) = (d j).toFun z) (i : I) (z : Z) :
    (r15DescFamilyChart A base e i).toFun ((n3pFamily_compare A base e C d comm).toFun z) =
      (d i).toFun z := comm base i z

/-- **Family chart-relative uniqueness.** No cocycle premise is assumed:
it is implied by the commuting realization (`r15DescFamily_cocycle_necessary`). -/
theorem n3pFamily_unique {Z : Type _} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (C : r15DescAlg (Sum O (Sigma P)) Z)
    (d : ∀ i, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (A i))
    (comm : ∀ i j z, (e i j).toFun ((d i).toFun z) = (d j).toFun z) :
    n3pExistsUnique (fun φ : r15DescHom C (r15DescFamilyGlue A base e) =>
      ∀ i z, (r15DescFamilyChart A base e i).toFun (φ.toFun z) = (d i).toFun z) :=
  ⟨(n3pFamily_compare A base e C d comm).tor15DescHom, fun i z => comm base i z,
    fun _φ hφ => n3pHom_ext _ _ (fun z => r15DescIso_injective (e base base)
      ((hφ base z).trans (comm base base z).symm))⟩

/-- Under the cocycle every self-transition is the identity. -/
theorem n3pCocycle_refl (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (i : I) (x : X i) : (e i i).toFun x = x :=
  r15DescIso_injective (e i i) (cocycle i i i x)

/-- **Base-chart independence.** Gluing at two bases yields algebras related
by the specified coherent isomorphism `e b b'`. -/
def n3pFamily_rebase (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x) (b b' : I) :
    r15DescIso (r15DescFamilyGlue A b e) (r15DescFamilyGlue A b' e) where
  toFun := (e b b').toFun
  invFun := (e b b').invFun
  left_inv := (e b b').left_inv
  right_inv := (e b b').right_inv
  map_op := by
    intro o x
    cases o with
    | inl o => exact (e b b').map_op o x
    | inr p =>
      obtain ⟨i, p⟩ := p
      have hinv : ∀ y, (e b b').toFun ((e b i).invFun y) = (e b' i).invFun y := by
        intro y
        apply r15DescIso_injective (e b' i)
        rw [cocycle b b' i, (e b i).right_inv, (e b' i).right_inv]
      change (e b b').toFun ((e b i).invFun ((A i).op (.inr p) ((e b i).toFun x))) =
        (e b' i).invFun ((A i).op (.inr p) ((e b' i).toFun ((e b b').toFun x)))
      rw [hinv, cocycle b b' i]

/-- The rebasing isomorphism commutes with every chart. -/
theorem n3pFamily_rebase_chart (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (b b' i : I) (x : X b) :
    (r15DescFamilyChart A b' e i).toFun ((n3pFamily_rebase A e cocycle b b').toFun x) =
      (r15DescFamilyChart A b e i).toFun x := cocycle b b' i x

/-- Rebasing is coherent: two steps agree with one, and a trivial rebase is
the identity. -/
theorem n3pFamily_rebase_trans (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (b b' b'' : I) (x : X b) :
    (n3pFamily_rebase A e cocycle b' b'').toFun ((n3pFamily_rebase A e cocycle b b').toFun x) =
      (n3pFamily_rebase A e cocycle b b'').toFun x := cocycle b b' b'' x

theorem n3pFamily_rebase_self (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (b : I) (x : X b) : (n3pFamily_rebase A e cocycle b b).toFun x = x :=
  n3pCocycle_refl A e cocycle b x

end family

/-! ## Controls -/

/-- Base independence is not raw equality: on the original patches the glues
at bases 0 and 1 have different private operation tables. -/
theorem n3pRebase_rawDiffer :
    (r15DescFamilyGlue r15DescPatch 0 r15DescGoodTransition).op (.inr ⟨0, ()⟩) false ≠
      (r15DescFamilyGlue r15DescPatch 1 r15DescGoodTransition).op (.inr ⟨0, ()⟩) false := by
  decide

theorem n3pRebase_nonidentity :
    (n3pFamily_rebase r15DescPatch r15DescGoodTransition r15DescGood_cocycle 0 1).toFun false =
      true := rfl

/-- Left chart for the automorphism control: negation, private negation. -/
def n3pAutLeft : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => Bool.not

/-- Right chart: negation, private identity. -/
def n3pAutRight : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => id

def n3pAutShared :
    r15DescIso (r15DescRestrict Sum.inl n3pAutLeft) (r15DescRestrict Sum.inl n3pAutRight) where
  toFun := Bool.not
  invFun := Bool.not
  map_op := fun _ _ => rfl
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def n3pAutGlue : r15DescAlg (Sum Unit (Sum Unit Unit)) Bool :=
  r15DescGlue n3pAutLeft n3pAutRight n3pAutShared

/-- Negation is a nontrivial automorphism of the glued algebra. -/
def n3pAutFlip : r15DescIso n3pAutGlue n3pAutGlue where
  toFun := Bool.not
  invFun := Bool.not
  map_op := by
    intro o x
    cases x <;> rcases o with a | b | c <;> rfl
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem n3pAut_distinct : n3pAutFlip ≠ r15DescIso_refl n3pAutGlue := by
  intro h
  have h' := congrArg (fun φ : r15DescIso n3pAutGlue n3pAutGlue => φ.toFun false) h
  exact absurd h' (by decide)

/-- **Unconstrained uniqueness is false.** Without fixing chart squares there
are two distinct isomorphisms from the glue to itself. -/
theorem n3pAut_not_unique : ¬ ∀ φ ψ : r15DescIso n3pAutGlue n3pAutGlue, φ = ψ :=
  fun h => n3pAut_distinct (h _ _)

end TreeCalculus.Gat
