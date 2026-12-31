/-
# Tree theories and varieties; the theories of tree-reflexive objects

`Tm.Theory` is a congruence on terms containing convertibility, and every
theory has a term model (`Theory.treeAlgebra`). This module states the algebraic
correspondence between theories and tree algebras in Lawvere and Birkhoff's
form, and then asks which theories come from tree-reflexive objects.

A theory need not be closed under substitution: the lazy-tree theory on open
terms reads variables as `⊥` and is not (`Tm.bt_not_invariant`). The theories
that are the theories of their own models are exactly the invariant ones,
that is, the fully invariant congruences; on closed terms every theory is
invariant.

For tree-reflexive objects the answer is partial but sharp. Every one of them
validates `Ω a = Ω b`, which is not a consequence of the five rules, so neither
convertibility nor the free algebra comes from a tree-reflexive object, and
tree-reflexive objects are not complete for the five rules. On closed terms,
the theories of honest tree-reflexive objects (those in which an element of
non-`⊥` shape is the element built from that shape) are exactly the theories
whose term model has a bottom, and the theories of bijective ones are those
whose term model has a bottom that is its only non-factorable element. The
lazy-tree theory is one of them; `TreeCalculus.NonLeast` gives a second,
non-sensible one.

Validity and freeness:
* `Tm.Holds`, `Tm.thy`                  validity under all assignments; the theory of an algebra
* `Tm.Theory.Invariant`, `Tm.thy_invariant`   closure under substitution
* **`Tm.Theory.holds_model_iff`**       an invariant theory is the theory of its term model
* **`Tm.Theory.thy_model_iff`**         ... and only invariant theories are
* **`Tm.Theory.free`**, `Tm.Theory.lift_unique`, `Tm.Theory.sat_of_extend`
                                        the term model is free among the algebras satisfying the
                                        theory, and only those algebras receive extensions
* `Tm.bt_not_invariant`                 the invariance hypothesis cannot be dropped

Theories and varieties:
* `Tm.Mod`, `Tm.thOf`, `Tm.galois`      the Galois connection between equations and classes
* **`Tm.thOf_mod`**                     its closed sets of equations are the invariant theories
* `Tm.AlgClass.IsVariety`, `Tm.mod_isVariety`   closure under images, subalgebras, products
* `Tm.holds_of_infinite`                equations in countably many variables suffice
* **`Tm.birkhoff`**                     a variety is the class of models of its equations
* **`Tm.theories_varieties`**           invariant theories and varieties correspond, order-reversingly

Tree-reflexive objects:
* `TreeAlgebra.factorable_of_injective`, `TreeAlgebra.IsBottom`
* `TreeReflexive.Carrier`, `TreeReflexive.d_fix_swap`   `fix swap` has shape `⊥` in every one
* **`Tm.holds_omega_app`**, `Tm.not_conv_omega_app`, **`Tm.tr_incomplete`**, `Tm.termModel_not_tr`
                                        every tree-reflexive object validates `Ω a = Ω b`, which is
                                        not convertible: convertibility is not their theory
* `TreeReflexive.Honest`, `TreeReflexive.isBottom`, `TreeReflexive.ofBottom`
                                        honest tree-reflexive objects are the algebras with a bottom
* **`Tm.closed_honest_iff`**, **`Tm.closed_bijective_iff`**   their closed theories
* `Tm.tr_consistent`, `Tm.holds_omega_strict`   their theories are consistent; in a bijective
                                        one, `Ω = Ω a`
* `Tm.bt_closed_lazy`, `Tm.bt_closed_bottom`   the lazy-tree theory is one of them

Not proved here: whether the closed theory of every tree-reflexive object is
the theory of an honest one; a characterization of the theories of
tree-reflexive objects on open terms (only `Ω a = Ω b` is shown to hold); which
closed theories have a term model with a bottom, beyond the two examples; the
statement of `Tm.theories_varieties` as a lattice anti-isomorphism in Mathlib's
sense (it is one, as any order isomorphism is); and anything about the initial
distributive category with partiality, iteration and a tree object.
-/
import TreeCalculus.ToposCore

namespace TreeCalculus

universe u v w x

/-! ## Validity, substitution, and the theory of an algebra -/

namespace Tm
open TreeAlgebra

section
variable {α : Type u}

/-- `t = s` holds in `A`: the two sides are equal under every assignment. -/
def Holds (A : Type v) [TreeAlgebra A] (t s : Tm α) : Prop :=
  ∀ ρ : α → A, interp ρ t = interp ρ s

/-- The theory of a tree algebra: the equations that hold in it. -/
def thy (A : Type v) [TreeAlgebra A] : Theory α where
  rel := Holds A
  refl := fun _ _ => rfl
  symm := fun h ρ => (h ρ).symm
  trans := fun h1 h2 ρ => (h1 ρ).trans (h2 ρ)
  app := fun h1 h2 ρ => by
    show interp ρ _ ⬝ interp ρ _ = interp ρ _ ⬝ interp ρ _
    rw [h1 ρ, h2 ρ]
  conv := fun h ρ => h.interp_eq ρ

theorem interp_subst {β : Type w} {A : Type v} [TreeAlgebra A] (σ : α → Tm β) (ρ : β → A) :
    ∀ t : Tm α, interp ρ (subst σ t) = interp (fun x => interp ρ (σ x)) t
  | L => rfl
  | V _ => rfl
  | f ∙ a => by
    show interp ρ (subst σ f) ⬝ interp ρ (subst σ a) = _
    rw [interp_subst σ ρ f, interp_subst σ ρ a]
    rfl

/-- A homomorphism commutes with interpretation. -/
theorem map_interp {A : Type v} {B : Type w} [TreeAlgebra A] [TreeAlgebra B]
    (h : TreeHom A B) (ρ : α → A) : ∀ t : Tm α, h.fn (interp ρ t) = interp (fun x => h.fn (ρ x)) t
  | L => h.map_node
  | V _ => rfl
  | f ∙ a => by
    show h.fn (interp ρ f ⬝ interp ρ a) = _
    rw [h.map_app, map_interp h ρ f, map_interp h ρ a]
    rfl

/-- A theory is invariant when it is closed under substitution of terms for
variables. These are the equational theories in the usual sense. -/
def Theory.Invariant (T : Theory α) : Prop :=
  ∀ (σ : α → Tm α) {t s : Tm α}, T.rel t s → T.rel (subst σ t) (subst σ s)

/-- The theory of an algebra is invariant. -/
theorem thy_invariant (A : Type v) [TreeAlgebra A] : (thy A : Theory α).Invariant := by
  intro σ t s h ρ
  show interp ρ (subst σ t) = interp ρ (subst σ s)
  rw [interp_subst, interp_subst]
  exact h _

/-- `A` satisfies `T`: every equation of `T` holds in `A`. -/
def Theory.Sat (T : Theory α) (A : Type v) [TreeAlgebra A] : Prop :=
  ∀ {t s : Tm α}, T.rel t s → Holds A t s

theorem Theory.interp_cls (T : Theory α) (σ : α → Tm α) :
    ∀ t : Tm α, interp (fun x => T.cls (σ x)) t = T.cls (subst σ t)
  | L => rfl
  | V _ => rfl
  | f ∙ a => by
    show interp _ f ⬝ interp _ a = _
    rw [T.interp_cls σ f, T.interp_cls σ a]
    rfl

theorem Theory.interp_var (T : Theory α) :
    ∀ t : Tm α, interp (fun x => T.cls (V x)) t = T.cls t
  | L => rfl
  | V _ => rfl
  | f ∙ a => by
    show interp _ f ⬝ interp _ a = _
    rw [T.interp_var f, T.interp_var a]
    rfl

/-- The generic assignment: every equation that holds in the model of `T`
belongs to `T`. -/
theorem Theory.rel_of_holds (T : Theory α) {t s : Tm α} (h : Holds T.Model t s) :
    T.rel t s := by
  have e := h (fun x => T.cls (V x))
  rw [T.interp_var, T.interp_var] at e
  exact T.cls_eq.mp e

/-- The model of an invariant theory satisfies it. -/
theorem Theory.sat_model (T : Theory α) (hT : T.Invariant) : T.Sat T.Model := by
  intro t s h ρ
  have e : ρ = fun x => T.cls (Classical.choose (Quotient.exists_rep (s := T.setoid) (ρ x))) :=
    funext fun x => (Classical.choose_spec (Quotient.exists_rep (s := T.setoid) (ρ x))).symm
  rw [e, T.interp_cls, T.interp_cls]
  exact T.cls_eq.mpr (hT _ h)

/-- **Completeness for invariant theories.** An equation holds in the model of
an invariant theory exactly when it belongs to the theory: `T = Th(Tm_T)`. -/
theorem Theory.holds_model_iff (T : Theory α) (hT : T.Invariant) {t s : Tm α} :
    Holds T.Model t s ↔ T.rel t s :=
  ⟨T.rel_of_holds, fun h => T.sat_model hT h⟩

/-- **The theories of their own models are exactly the invariant ones.** -/
theorem Theory.thy_model_iff (T : Theory α) :
    (∀ t s, Holds T.Model t s ↔ T.rel t s) ↔ T.Invariant := by
  constructor
  · intro h σ t s hts
    exact (h _ _).mp (thy_invariant T.Model σ ((h t s).mpr hts))
  · intro hT t s
    exact T.holds_model_iff hT

/-! ### The model of a theory is free among the algebras satisfying it -/

/-- The extension of an assignment to the model of `T`. -/
def Theory.lift (T : Theory α) {A : Type v} [TreeAlgebra A] (hA : T.Sat A) (ρ : α → A) :
    T.Model → A :=
  Quotient.lift (s := T.setoid) (interp ρ) (fun _ _ h => hA h ρ)

theorem Theory.lift_cls (T : Theory α) {A : Type v} [TreeAlgebra A] (hA : T.Sat A)
    (ρ : α → A) (t : Tm α) : T.lift hA ρ (T.cls t) = interp ρ t := rfl

/-- The extension is a homomorphism extending the assignment. -/
def Theory.liftHom (T : Theory α) {A : Type v} [TreeAlgebra A] (hA : T.Sat A) (ρ : α → A) :
    TreeHom T.Model A where
  fn := T.lift hA ρ
  map_node := rfl
  map_app := by
    intro a b
    induction a using Quotient.ind
    induction b using Quotient.ind
    rfl

theorem Theory.liftHom_var (T : Theory α) {A : Type v} [TreeAlgebra A] (hA : T.Sat A)
    (ρ : α → A) (x : α) : (T.liftHom hA ρ).fn (T.cls (V x)) = ρ x := rfl

/-- A homomorphism out of the model of `T` is computed by interpretation. -/
theorem Theory.hom_cls (T : Theory α) {A : Type v} [TreeAlgebra A]
    (h : TreeHom T.Model A) (t : Tm α) :
    h.fn (T.cls t) = interp (fun x => h.fn (T.cls (V x))) t := by
  rw [← T.interp_var t, map_interp]

/-- **Uniqueness of the extension.** -/
theorem Theory.lift_unique (T : Theory α) {A : Type v} [TreeAlgebra A] (hA : T.Sat A)
    (ρ : α → A) (h : TreeHom T.Model A) (hv : ∀ x, h.fn (T.cls (V x)) = ρ x) :
    ∀ q, h.fn q = T.lift hA ρ q := by
  intro q
  induction q using Quotient.ind with
  | _ t =>
    show h.fn (T.cls t) = interp ρ t
    rw [T.hom_cls]
    exact congrArg (fun r => interp r t) (funext hv)

/-- Extensions exist only into algebras satisfying `T`. -/
theorem Theory.sat_of_extend (T : Theory α) (A : Type v) [TreeAlgebra A]
    (h : ∀ ρ : α → A, ∃ g : TreeHom T.Model A, ∀ x, g.fn (T.cls (V x)) = ρ x) : T.Sat A := by
  intro t s hts ρ
  obtain ⟨g, hg⟩ := h ρ
  have e1 := T.hom_cls g t
  have e2 := T.hom_cls g s
  rw [funext hg] at e1 e2
  rw [← e1, ← e2, (T.cls_eq).mpr hts]

/-- **The model of an invariant theory is free.** It satisfies the theory, and
every assignment into an algebra satisfying the theory extends to a
homomorphism; by `Theory.lift_unique` the extension is unique. -/
theorem Theory.free (T : Theory α) (hT : T.Invariant) :
    T.Sat T.Model ∧ ∀ (A : Type v) [TreeAlgebra A], T.Sat A → ∀ ρ : α → A,
      ∃ g : TreeHom T.Model A, ∀ x, g.fn (T.cls (V x)) = ρ x :=
  ⟨T.sat_model hT, fun _ _ hA ρ => ⟨T.liftHom hA ρ, fun _ => rfl⟩⟩

/-- The invariance hypothesis cannot be dropped: the lazy-tree theory on open
terms (variables read as `⊥`) is a theory but not an invariant one, so it is
not the theory of its own model. -/
theorem bt_not_invariant (x : α) : ¬ (btTheory α).Invariant := by
  intro h
  have h1 : BTeq (V x : Tm α) omega := (conv_ne_bteq x).1
  have h2 := h (fun _ => L) h1
  rw [subst_omega] at h2
  have h3 : Approx .leaf (omega : Tm α) := (h2 .leaf).mp (.leaf (.refl _))
  cases h3 with
  | leaf ht => exact omega_not_hnf (.inl ht)

end

/-! ## Classes of algebras and the Galois connection -/

/-- A class of tree algebras in universe `v`. -/
def AlgClass : Type (v + 1) := ∀ (A : Type v), [TreeAlgebra A] → Prop

section
variable {α : Type u}

/-- The algebras in which a set of equations holds. -/
def Mod (E : Tm α → Tm α → Prop) : AlgClass.{v} :=
  fun A _ => ∀ t s, E t s → Holds A t s

/-- The theory of a class: the equations that hold in all its members. -/
def thOf (K : AlgClass.{v}) : Theory α where
  rel t s := ∀ (A : Type v) [TreeAlgebra A], K A → Holds A t s
  refl := fun _ _ _ _ _ => rfl
  symm := fun h A _ hA ρ => (h A hA ρ).symm
  trans := fun h1 h2 A _ hA ρ => (h1 A hA ρ).trans (h2 A hA ρ)
  app := fun h1 h2 A _ hA => (thy A).app (h1 A hA) (h2 A hA)
  conv := fun h _ _ _ ρ => h.interp_eq ρ

theorem thOf_invariant (K : AlgClass.{v}) : (thOf K : Theory α).Invariant :=
  fun σ _ _ h A _ hA => thy_invariant A σ (h A hA)

/-- **The Galois connection.** A set of equations holds in every member of a
class exactly when every member of the class satisfies the equations. -/
theorem galois (E : Tm α → Tm α → Prop) (K : AlgClass.{v}) :
    (∀ t s, E t s → (thOf K : Theory α).rel t s) ↔ (∀ (A : Type v) [TreeAlgebra A], K A → Mod E A) :=
  ⟨fun h A _ hA t s hts => h t s hts A hA, fun h t s hts A _ hA => h A hA t s hts⟩

/-- **The closed theories are the invariant ones.** The theory of the models
of an invariant theory is the theory itself, for any type of variables. -/
theorem thOf_mod (T : Theory α) (hT : T.Invariant) (t s : Tm α) :
    (thOf (Mod T.rel : AlgClass.{u})).rel t s ↔ T.rel t s := by
  constructor
  · intro h
    exact T.rel_of_holds (h T.Model (fun _ _ hts => T.sat_model hT hts))
  · intro h A _ hA
    exact hA t s h

/-- Conversely a closed set of equations is an invariant theory. -/
theorem thOf_mod_invariant (E : Tm α → Tm α → Prop)
    (h : ∀ t s, (thOf (Mod E : AlgClass.{u})).rel t s ↔ E t s) :
    ∃ T : Theory α, T.Invariant ∧ ∀ t s, T.rel t s ↔ E t s :=
  ⟨thOf (Mod E : AlgClass.{u}), thOf_invariant _, h⟩

theorem mod_antitone {E E' : Tm α → Tm α → Prop} (h : ∀ t s, E t s → E' t s)
    (A : Type v) [TreeAlgebra A] : Mod E' A → Mod E A :=
  fun hA t s hts => hA t s (h t s hts)

theorem thOf_antitone {K K' : AlgClass.{v}} (h : ∀ (A : Type v) [TreeAlgebra A], K A → K' A)
    (t s : Tm α) : (thOf K').rel t s → (thOf K).rel t s :=
  fun hts A _ hA => hts A (h A hA)

/-- On invariant theories, `Mod` reflects the order. -/
theorem le_iff_mod (T T' : Theory α) (hT' : T'.Invariant) :
    (∀ t s, T.rel t s → T'.rel t s) ↔
      ∀ (A : Type u) [TreeAlgebra A], Mod T'.rel A → Mod T.rel A := by
  constructor
  · intro h A _ hA; exact mod_antitone h A hA
  · intro h t s hts
    exact (thOf_mod T' hT' t s).mp (fun A _ hA => h A hA t s hts)

end

/-! ## Varieties and Birkhoff's theorem -/

/-- The product of a family of tree algebras, computed componentwise. -/
instance piTreeAlgebra {ι : Type w} (B : ι → Type v) [∀ i, TreeAlgebra (B i)] :
    TreeAlgebra (∀ i, B i) where
  node := fun _ => △
  app f g := fun i => f i ⬝ g i
  ruleK y z := funext fun i => ruleK (y i) (z i)
  ruleS x y z := funext fun i => ruleS (x i) (y i) (z i)
  ruleLeaf w x y := funext fun i => ruleLeaf (w i) (x i) (y i)
  ruleStem w x y u := funext fun i => ruleStem (w i) (x i) (y i) (u i)
  ruleFork w x y u v := funext fun i => ruleFork (w i) (x i) (y i) (u i) (v i)

/-- A variety: a class closed under homomorphic images, under algebras that
embed into a member (subalgebras, up to isomorphism), and under products of
families indexed by a type of the same universe. -/
structure AlgClass.IsVariety (K : AlgClass.{v}) : Prop where
  image : ∀ (A B : Type v) [TreeAlgebra A] [TreeAlgebra B] (h : TreeHom A B),
    Function.Surjective h.fn → K A → K B
  sub : ∀ (A B : Type v) [TreeAlgebra A] [TreeAlgebra B] (h : TreeHom A B),
    Function.Injective h.fn → K B → K A
  prod : ∀ (ι : Type v) (B : ι → Type v) [∀ i, TreeAlgebra (B i)],
    (∀ i, K (B i)) → K (∀ i, B i)

section
variable {α : Type u}

theorem interp_pi {ι : Type w} {B : ι → Type v} [∀ i, TreeAlgebra (B i)]
    (ρ : α → ∀ i, B i) (i : ι) : ∀ t : Tm α, interp ρ t i = interp (fun x => ρ x i) t
  | L => rfl
  | V _ => rfl
  | f ∙ a => by
    show interp ρ f i ⬝ interp ρ a i = _
    rw [interp_pi ρ i f, interp_pi ρ i a]
    rfl

/-- **Every equationally defined class is a variety.** -/
theorem mod_isVariety (E : Tm α → Tm α → Prop) : (Mod E : AlgClass.{v}).IsVariety where
  image := by
    intro A B _ _ h hs hA t s hts ρ
    let ρ' : α → A := fun x => Classical.choose (hs (ρ x))
    have e : ρ = fun x => h.fn (ρ' x) :=
      funext fun x => (Classical.choose_spec (hs (ρ x))).symm
    rw [e, ← map_interp, ← map_interp, hA t s hts ρ']
  sub := by
    intro A B _ _ h hi hB t s hts ρ
    apply hi
    rw [map_interp, map_interp]
    exact hB t s hts _
  prod := by
    intro ι B _ hB t s hts ρ
    funext i
    rw [interp_pi, interp_pi]
    exact hB i t s hts _

/-! ### Finite support: equations in any variables reduce to equations in
infinitely many -/

/-- The variables of a term. -/
def vars : Tm α → List α
  | L => []
  | V x => [x]
  | f ∙ a => vars f ++ vars a

theorem interp_congr {A : Type v} [TreeAlgebra A] {ρ ρ' : α → A} :
    ∀ t : Tm α, (∀ x ∈ vars t, ρ x = ρ' x) → interp ρ t = interp ρ' t
  | L, _ => rfl
  | V x, h => h x (List.mem_singleton.mpr rfl)
  | f ∙ a, h => by
    show interp ρ f ⬝ interp ρ a = interp ρ' f ⬝ interp ρ' a
    rw [interp_congr f (fun x hx => h x (List.mem_append_left _ hx)),
      interp_congr a (fun x hx => h x (List.mem_append_right _ hx))]

/-- If an algebra satisfies the equations of a class in a countably infinite
supply of variables, it satisfies them in any type of variables. -/
theorem holds_of_infinite {β : Type w} (ι : Nat → α) (hι : Function.Injective ι)
    (K : AlgClass.{v}) {A : Type x} [TreeAlgebra A]
    (hA : ∀ t s : Tm α, (thOf K).rel t s → Holds A t s) :
    ∀ t s : Tm β, (thOf K).rel t s → Holds A t s := by
  classical
  intro t s hts ρ
  let l := vars t ++ vars s
  let r : β → α := fun y => ι (l.idxOf y)
  have hr : ∀ y ∈ l, ∀ y' ∈ l, r y = r y' → y = y' := by
    intro y hy y' hy' e
    have e' : l.idxOf y = l.idxOf y' := hι e
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy')
    simp only [e'] at h1
    exact h1.symm.trans h2
  let σ : β → Tm α := fun y => V (r y)
  have hσ : (thOf K).rel (subst σ t) (subst σ s) := by
    intro B _ hB ρ'
    rw [interp_subst, interp_subst]
    exact hts B hB _
  let ρ' : α → A := fun a =>
    if h : ∃ y ∈ l, r y = a then ρ (Classical.choose h) else △
  have hρ' : ∀ y ∈ l, ρ' (r y) = ρ y := by
    intro y hy
    have h : ∃ y' ∈ l, r y' = r y := ⟨y, hy, rfl⟩
    show (if h : ∃ y' ∈ l, r y' = r y then ρ (Classical.choose h) else △) = ρ y
    split
    · rename_i h'
      obtain ⟨hm, he⟩ := Classical.choose_spec h'
      rw [hr _ hm y hy he]
    · contradiction
  have e := hA _ _ hσ ρ'
  rw [interp_subst, interp_subst] at e
  rw [interp_congr t (fun y hy => (hρ' y (List.mem_append_left _ hy)).symm),
    interp_congr s (fun y hy => (hρ' y (List.mem_append_right _ hy)).symm)]
  exact e

end

/-- A witness that an equation fails somewhere in a class. -/
structure Sep (K : AlgClass.{u}) {β : Type u} (t s : Tm β) where
  B : Type u
  inst : TreeAlgebra B
  mem : @K B inst
  ρ : β → B
  ne : @interp β B inst ρ t ≠ @interp β B inst ρ s

theorem sep_nonempty {K : AlgClass.{u}} {β : Type u} {t s : Tm β}
    (h : ¬ (thOf K).rel t s) : Nonempty (Sep K t s) := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro B _ hB ρ
  apply Classical.byContradiction
  intro hne
  exact hn ⟨⟨B, inferInstance, hB, ρ, hne⟩⟩

/-- **Birkhoff's theorem, core form.** A variety contains every algebra that
satisfies its equations in the algebra's own elements as variables. -/
theorem birkhoff_core {K : AlgClass.{u}} (hK : K.IsVariety) (A : Type u) [TreeAlgebra A]
    (hA : ∀ t s : Tm A, (thOf K).rel t s → Holds A t s) : K A := by
  let T : Theory A := thOf K
  let I : Type u := {p : Tm A × Tm A // ¬ T.rel p.1 p.2}
  let w : ∀ i : I, Sep K i.1.1 i.1.2 := fun i => Classical.choice (sep_nonempty i.2)
  let B : I → Type u := fun i => (w i).B
  letI : ∀ i, TreeAlgebra (B i) := fun i => (w i).inst
  have hP : K (∀ i, B i) := hK.prod I B (fun i => (w i).mem)
  have hPsat : T.Sat (∀ i, B i) := fun hts => hts _ hP
  let g := T.liftHom hPsat (fun a i => (w i).ρ a)
  have hg : Function.Injective g.fn := by
    intro p q hpq
    induction p using Quotient.ind with | _ t =>
    induction q using Quotient.ind with | _ s =>
    apply T.cls_eq.mpr
    apply Classical.byContradiction
    intro hn
    have e : (interp (fun a i => (w i).ρ a) t : ∀ i, B i) ⟨(t, s), hn⟩
        = (interp (fun a i => (w i).ρ a) s : ∀ i, B i) ⟨(t, s), hn⟩ := congrFun hpq ⟨(t, s), hn⟩
    rw [interp_pi, interp_pi] at e
    exact (w ⟨(t, s), hn⟩).ne e
  have hF : K T.Model := hK.sub _ _ g hg hP
  have hAsat : T.Sat A := fun hts => hA _ _ hts
  let f := T.liftHom hAsat id
  have hf : Function.Surjective f.fn := fun a => ⟨T.cls (V a), rfl⟩
  exact hK.image _ _ f hf hF

/-- **Birkhoff's theorem.** With a countably infinite supply of variables, a
variety is exactly the class of algebras satisfying its equations. -/
theorem birkhoff {α : Type u} (ι : Nat → α) (hι : Function.Injective ι) {K : AlgClass.{u}}
    (hK : K.IsVariety) (A : Type u) [TreeAlgebra A] :
    K A ↔ Mod (thOf K : Theory α).rel A :=
  ⟨fun hA _ _ hts => hts A hA,
   fun hA => birkhoff_core hK A (holds_of_infinite ι hι K hA)⟩

/-- **Theories and varieties.** With a countably infinite supply of variables,
`T ↦ Mod T` and `K ↦ thOf K` are mutually inverse and order-reversing between
invariant theories and varieties. -/
theorem theories_varieties {α : Type u} (ι : Nat → α) (hι : Function.Injective ι) :
    (∀ T : Theory α, T.Invariant → (Mod T.rel : AlgClass.{u}).IsVariety ∧
        ∀ t s, (thOf (Mod T.rel : AlgClass.{u})).rel t s ↔ T.rel t s)
    ∧ (∀ K : AlgClass.{u}, K.IsVariety → (thOf K : Theory α).Invariant ∧
        ∀ (A : Type u) [TreeAlgebra A], Mod (thOf K : Theory α).rel A ↔ K A)
    ∧ (∀ T T' : Theory α, T.Invariant → T'.Invariant →
        ((∀ t s, T.rel t s → T'.rel t s) ↔
          ∀ (A : Type u) [TreeAlgebra A], Mod T'.rel A → Mod T.rel A))
    ∧ (∀ K K' : AlgClass.{u}, K.IsVariety → K'.IsVariety →
        ((∀ (A : Type u) [TreeAlgebra A], K A → K' A) ↔
          ∀ t s, (thOf K' : Theory α).rel t s → (thOf K : Theory α).rel t s)) := by
  refine ⟨fun T hT => ⟨mod_isVariety _, thOf_mod T hT⟩,
    fun K hK => ⟨thOf_invariant K, fun A _ => (birkhoff ι hι hK A).symm⟩,
    fun T T' _ hT' => le_iff_mod T T' hT', fun K K' _ hK' => ⟨fun h => thOf_antitone h, ?_⟩⟩
  intro h A _ hA
  exact (birkhoff ι hι hK' A).mpr (fun t s hts => h t s hts A hA)

end Tm

/-! ## Extracting the parts of a factorable element -/

namespace TreeAlgebra

/-- An injective homomorphism reflects factorability: if the image of `x` is a
leaf, a stem or a fork, so is `x`. -/
theorem factorable_of_injective {A : Type u} {B : Type v} [TreeAlgebra A] [TreeAlgebra B]
    (φ : TreeHom A B) (hφ : Function.Injective φ.fn) {x : A} (h : Factorable (φ.fn x)) :
    Factorable x := by
  have hK : φ.fn K = K := by
    show φ.fn (△ ⬝ △) = △ ⬝ △
    rw [φ.map_app, φ.map_node]
  have hI : φ.fn I = I := by
    show φ.fn (△ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ △) = △ ⬝ (△ ⬝ (△ ⬝ △)) ⬝ △
    simp only [φ.map_app, φ.map_node]
  have hT : ∀ a b c : A, φ.fn (triage a b c) = triage (φ.fn a) (φ.fn b) (φ.fn c) := by
    intro a b c
    show φ.fn (△ ⬝ (△ ⬝ a ⬝ b) ⬝ c) = △ ⬝ (△ ⬝ φ.fn a ⬝ φ.fn b) ⬝ φ.fn c
    simp only [φ.map_app, φ.map_node]
  rcases h with h | ⟨u, h⟩ | ⟨u, v, h⟩
  · exact .inl (hφ (h.trans φ.map_node.symm))
  · refine .inr (.inl ⟨triage △ I △ ⬝ x, hφ ?_⟩)
    rw [φ.map_app, φ.map_node, φ.map_app, hT, φ.map_node, hI, h, triage_stem, I_app]
  · refine .inr (.inr ⟨triage △ △ K ⬝ x, triage △ △ (K ⬝ I) ⬝ x, hφ ?_⟩)
    rw [φ.map_app, φ.map_app, φ.map_node, φ.map_app, φ.map_app, hT, hT, φ.map_app,
      φ.map_node, hK, hI, h, triage_fork, triage_fork, K_app, K_app, I_app]

/-- A bottom element: an element outside the three shapes onto which every
element outside the three shapes collapses under application, and which
absorbs the two positions where the evaluator inspects a shape. -/
structure IsBottom {A : Type v} [TreeAlgebra A] (b : A) : Prop where
  not_factorable : ¬ Factorable b
  app : ∀ x, ¬ Factorable x → ∀ z, x ⬝ z = b
  fork : ∀ x, ¬ Factorable x → ∀ y z, △ ⬝ x ⬝ y ⬝ z = b
  triage : ∀ w x y z, ¬ Factorable z → triage w x y ⬝ z = b

end TreeAlgebra

/-! ## The theories of tree-reflexive objects -/

namespace TreeReflexive
open TreeAlgebra

section
variable {U : Type u} (R : TreeReflexive U)

/-- The carrier of a tree-reflexive object, as a tree algebra. -/
def Carrier (_R : TreeReflexive U) : Type u := U

instance (R : TreeReflexive U) : TreeAlgebra R.Carrier := R.toTreeAlgebra

/-- The structure maps, typed at the carrier. -/
def cC (s : Shape R.Carrier) : R.Carrier := R.c s
def dC (x : R.Carrier) : Shape R.Carrier := R.d x

theorem dcC (s : Shape R.Carrier) : R.dC (R.cC s) = s := R.dc s

/-- The evaluator equation, in the algebra's notation. -/
theorem app_eqC (a z : R.Carrier) : a ⬝ z =
    match R.dC a with
    | .bot => R.cC .bot
    | .leaf => R.cC (.stem z)
    | .stem u => R.cC (.fork u z)
    | .fork p y =>
      match R.dC p with
      | .bot => R.cC .bot
      | .leaf => y
      | .stem x => (x ⬝ z) ⬝ (y ⬝ z)
      | .fork w x =>
        match R.dC z with
        | .bot => R.cC .bot
        | .leaf => w
        | .stem u => x ⬝ u
        | .fork u v => (y ⬝ u) ⬝ v := by
  show R.app a z = _
  rw [R.app_eq a z]
  simp only [dC, cC]
  rcases R.d a with _ | _ | u | ⟨p, y⟩ <;> dsimp only <;> try rfl
  rcases R.d p with _ | _ | x | ⟨w, x⟩ <;> dsimp only <;> try rfl
  rcases R.d z with _ | _ | u | ⟨u, v⟩ <;> rfl

theorem node_eq : (△ : R.Carrier) = R.cC .leaf := rfl

theorem stem_eq (u : R.Carrier) : (△ ⬝ u : R.Carrier) = R.cC (.stem u) := R.app_leaf u

theorem fork_eq (u v : R.Carrier) : (△ ⬝ u ⬝ v : R.Carrier) = R.cC (.fork u v) := by
  rw [stem_eq]; exact R.app_stem u v

theorem triage_eq (w x y : R.Carrier) :
    (triage w x y : R.Carrier) = R.cC (.fork (R.cC (.fork w x)) y) := by
  show △ ⬝ (△ ⬝ w ⬝ x) ⬝ y = _
  rw [fork_eq, fork_eq]

/-- An element whose shape is `⊥` applies like `⊥`. -/
theorem app_of_bot {a : R.Carrier} (h : R.dC a = .bot) (z : R.Carrier) :
    a ⬝ z = R.cC .bot := by
  rw [R.app_eqC, h]

theorem fork_of_bot {p : R.Carrier} (h : R.dC p = .bot) (y z : R.Carrier) :
    △ ⬝ p ⬝ y ⬝ z = R.cC .bot := by
  rw [fork_eq, R.app_eqC]
  simp only [R.dcC, h]

theorem triage_of_bot (w x y : R.Carrier) {z : R.Carrier} (h : R.dC z = .bot) :
    triage w x y ⬝ z = R.cC .bot := by
  rw [triage_eq, R.app_eqC]
  simp only [R.dcC, h]

/-- A triage inspects only the shape of its argument. -/
theorem triage_shape (w x y z : R.Carrier) :
    triage w x y ⬝ z = triage w x y ⬝ R.cC (R.dC z) := by
  rw [triage_eq, R.app_eqC, R.app_eqC _ (R.cC (R.dC z))]
  simp only [R.dcC]

/-- **The canonical divergent element has shape `⊥`** in every tree-reflexive
object. -/
theorem d_fix_swap : R.dC (fix swap) = .bot := by
  have hx : (swap : R.Carrier) ⬝ fix swap = fix swap := fix_eq swap
  generalize (fix swap : R.Carrier) = x at hx ⊢
  rw [show (swap : R.Carrier) = triage (△ ⬝ △) (K ⬝ △) (K ⬝ (K ⬝ △)) from rfl,
    triage_shape] at hx
  cases hd : R.dC x with
  | bot => rfl
  | leaf =>
    rw [hd, ← node_eq, triage_leaf, stem_eq] at hx
    rw [← hx, R.dcC] at hd
    cases hd
  | stem u =>
    rw [hd, ← stem_eq, triage_stem, K_app] at hx
    rw [← hx, node_eq, R.dcC] at hd
    cases hd
  | fork u v =>
    rw [hd, ← fork_eq, triage_fork, K_app, K_app] at hx
    rw [← hx, node_eq, R.dcC] at hd
    cases hd

end
end TreeReflexive

namespace Tm
open TreeAlgebra
variable {α : Type u}

theorem interp_omega {A : Type v} [TreeAlgebra A] (ρ : α → A) :
    interp ρ (omega : Tm α) = fix swap := rfl

/-- In a tree-reflexive object the divergent term applied to anything is `⊥`. -/
theorem omega_app_tr {U : Type v} (R : TreeReflexive U) (ρ : α → R.Carrier) (a : Tm α) :
    interp ρ (omega ∙ a) = R.cC .bot :=
  R.app_of_bot R.d_fix_swap _

/-- **Every tree-reflexive object validates `Ω a = Ω b`.** -/
theorem holds_omega_app {U : Type v} (R : TreeReflexive U) (a b : Tm α) :
    Holds R.Carrier (omega ∙ a) (omega ∙ b) :=
  fun ρ => (omega_app_tr R ρ a).trans (omega_app_tr R ρ b).symm

/-- Applying a term without head normal form never fires a rule at the head. -/
theorem par_app_of_not_hnf {f a t : Tm α} (hf : ¬ HNF f) (h : Par (f ∙ a) t) :
    ∃ f' a', t = f' ∙ a' ∧ Par f f' ∧ Par a a' := by
  cases h with
  | app h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  | k _ _ => exact absurd (.inr (.inr ⟨_, _, .refl _⟩)) hf
  | s _ _ _ => exact absurd (.inr (.inr ⟨_, _, .refl _⟩)) hf
  | tl _ _ _ => exact absurd (.inr (.inr ⟨_, _, .refl _⟩)) hf
  | ts _ _ _ _ => exact absurd (.inr (.inr ⟨_, _, .refl _⟩)) hf
  | tf _ _ _ _ _ => exact absurd (.inr (.inr ⟨_, _, .refl _⟩)) hf

theorem not_hnf_of_red {f f' : Tm α} (hf : ¬ HNF f) (h : Red f f') : ¬ HNF f' := by
  rintro (h' | ⟨u, h'⟩ | ⟨u, v, h'⟩)
  · exact hf (.inl (h.trans h'))
  · exact hf (.inr (.inl ⟨u, h.trans h'⟩))
  · exact hf (.inr (.inr ⟨u, v, h.trans h'⟩))

theorem red_app_of_not_hnf {f a t : Tm α} (hf : ¬ HNF f) (h : Red (f ∙ a) t) :
    ∃ f' a', t = f' ∙ a' ∧ Red f f' ∧ Red a a' := by
  induction h with
  | refl => exact ⟨f, a, rfl, .refl _, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨f', a', rfl, hf', ha'⟩ := ih
    obtain ⟨f'', a'', rfl, h1, h2⟩ := par_app_of_not_hnf (not_hnf_of_red hf hf') hp
    exact ⟨f'', a'', rfl, .tail hf' h1, .tail ha' h2⟩

/-- The two sides of `Ω △ = Ω (△ △)` are not convertible. -/
theorem not_conv_omega_app : ¬ Conv (omega ∙ L : Tm α) (omega ∙ (L ∙ L)) := by
  intro h
  obtain ⟨c, h1, h2⟩ := church_rosser h
  obtain ⟨f1, a1, rfl, _, ha1⟩ := red_app_of_not_hnf omega_not_hnf h1
  obtain ⟨f2, a2, e, _, ha2⟩ := red_app_of_not_hnf omega_not_hnf h2
  have e1 : a1 = L := (Tree.toTm_normal (α := α) .leaf).red ha1
  have e2 : a2 = L ∙ L := (Tree.toTm_normal (α := α) (.stem .leaf)).red ha2
  injection e with _ e3
  rw [e1, e2] at e3
  cases e3

/-- **Convertibility is not the theory of any tree-reflexive object**, on any
type of variables. -/
theorem thy_tr_ne_conv {U : Type v} (R : TreeReflexive U) :
    (thy R.Carrier : Theory α).rel (omega ∙ L) (omega ∙ (L ∙ L))
      ∧ ¬ Conv (omega ∙ L : Tm α) (omega ∙ (L ∙ L)) :=
  ⟨holds_omega_app R _ _, not_conv_omega_app⟩

/-- **Tree-reflexive objects are not complete for convertibility.** There are
closed terms equal in every tree-reflexive object that are not convertible;
compare `Tm.conv_iff_valid`. -/
theorem tr_incomplete : ∃ t s : Tm Empty, ¬ Conv t s ∧
    ∀ (U : Type v) (R : TreeReflexive U), Holds R.Carrier t s :=
  ⟨omega ∙ L, omega ∙ (L ∙ L), not_conv_omega_app, fun _ R => holds_omega_app R _ _⟩

/-- The free tree algebra carries no tree-reflexive structure with its own
leaf and application. -/
theorem termModel_not_tr :
    ¬ ∃ R : TreeReflexive (TermModel α), R.c .leaf = △ ∧ ∀ a b, R.app a b = a ⬝ b := by
  rintro ⟨R, hl, ha⟩
  have key : ∀ t : Tm α, interp (A := R.Carrier) (fun x => (convTheory α).cls (V x)) t
      = (convTheory α).cls t := by
    intro t
    induction t with
    | L => exact hl
    | V x => rfl
    | A f a ihf iha =>
      exact (ha _ _).trans (by rw [ihf, iha]; rfl)
  have e := holds_omega_app (α := α) R L (L ∙ L) (fun x => (convTheory α).cls (V x))
  rw [key, key] at e
  exact not_conv_omega_app ((convTheory α).cls_eq.mp e)

end Tm

/-! ## Tree-reflexive objects as tree algebras with a bottom -/

namespace TreeReflexive
open TreeAlgebra

section
variable {U : Type u} (R : TreeReflexive U)

/-- A tree-reflexive object is honest when every element whose shape is not
`⊥` is the element built from that shape. Objects whose structure map is
surjective, such as the lazy trees, are honest. -/
def Honest : Prop := ∀ x : U, R.d x ≠ .bot → R.c (R.d x) = x

theorem honest_of_surjective (hs : Function.Surjective R.c) : R.Honest := by
  intro x _
  obtain ⟨s, rfl⟩ := hs x
  rw [R.dc]

theorem cC_dC_of_surjective (hs : Function.Surjective R.c) (x : R.Carrier) :
    R.cC (R.dC x) = x := by
  obtain ⟨s, rfl⟩ := hs x
  show R.c (R.d (R.c s)) = R.c s
  rw [R.dc]

theorem cC_injective {s s' : Shape R.Carrier} (h : R.cC s = R.cC s') : s = s' := by
  have e := congrArg R.dC h
  rwa [R.dcC, R.dcC] at e

/-- In an honest object, an element outside the three shapes has shape `⊥`. -/
theorem dC_eq_bot (hR : R.Honest) {x : R.Carrier} (hx : ¬ Factorable x) : R.dC x = .bot := by
  have hx' : R.dC x ≠ .bot → R.cC (R.dC x) = x := hR x
  cases hd : R.dC x with
  | bot => rfl
  | leaf =>
    have e := hx' (by rw [hd]; nofun)
    rw [hd, ← node_eq] at e
    exact absurd (.inl e.symm) hx
  | stem u =>
    have e := hx' (by rw [hd]; nofun)
    rw [hd, ← stem_eq] at e
    exact absurd (.inr (.inl ⟨u, e.symm⟩)) hx
  | fork u v =>
    have e := hx' (by rw [hd]; nofun)
    rw [hd, ← fork_eq] at e
    exact absurd (.inr (.inr ⟨u, v, e.symm⟩)) hx

theorem cC_bot_not_factorable : ¬ Factorable (R.cC .bot) := by
  rintro (h | ⟨u, h⟩ | ⟨u, v, h⟩)
  · rw [node_eq] at h; cases R.cC_injective h
  · rw [stem_eq] at h; cases R.cC_injective h
  · rw [fork_eq] at h; cases R.cC_injective h

/-- **In an honest tree-reflexive object, `c ⊥` is a bottom.** -/
theorem isBottom (hR : R.Honest) : IsBottom (R.cC .bot) where
  not_factorable := R.cC_bot_not_factorable
  app := fun _ hx z => R.app_of_bot (R.dC_eq_bot hR hx) z
  fork := fun _ hx y z => R.fork_of_bot (R.dC_eq_bot hR hx) y z
  triage := fun w x y _ hz => R.triage_of_bot w x y (R.dC_eq_bot hR hz)

/-- In a tree-reflexive object with surjective structure map, `c ⊥` is the only
element outside the three shapes. -/
theorem eq_bot_of_surjective (hs : Function.Surjective R.c) {x : R.Carrier}
    (hx : ¬ Factorable x) : x = R.cC .bot := by
  rw [← R.cC_dC_of_surjective hs x, R.dC_eq_bot (R.honest_of_surjective hs) hx]

/-- An algebra embedded in an honest tree-reflexive object, with `c ⊥` in the
image, has a bottom. -/
theorem isBottom_of_embedding (hR : R.Honest) {A : Type v} [TreeAlgebra A]
    (φ : TreeHom A R.Carrier) (hφ : Function.Injective φ.fn) (b : A)
    (hb : φ.fn b = R.cC .bot) : IsBottom b := by
  have hnf : ∀ x : A, ¬ Factorable x → R.dC (φ.fn x) = .bot :=
    fun x hx => R.dC_eq_bot hR (fun h => hx (factorable_of_injective φ hφ h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply R.cC_bot_not_factorable
    rw [← hb]
    rcases h with h | ⟨u, h⟩ | ⟨u, v, h⟩
    · exact .inl (by rw [h, φ.map_node])
    · exact .inr (.inl ⟨φ.fn u, by rw [h, φ.map_app, φ.map_node]⟩)
    · exact .inr (.inr ⟨φ.fn u, φ.fn v, by rw [h, φ.map_app, φ.map_app, φ.map_node]⟩)
  · intro x hx z
    apply hφ
    rw [φ.map_app, hb]
    exact R.app_of_bot (hnf x hx) _
  · intro x hx y z
    apply hφ
    rw [φ.map_app, φ.map_app, φ.map_app, φ.map_node, hb]
    exact R.fork_of_bot (hnf x hx) _ _
  · intro w x y z hz
    apply hφ
    rw [hb]
    show φ.fn (△ ⬝ (△ ⬝ w ⬝ x) ⬝ y ⬝ z) = _
    rw [φ.map_app, φ.map_app, φ.map_app, φ.map_app, φ.map_app, φ.map_node]
    exact R.triage_of_bot _ _ _ (hnf z hz)

end

/-! ### From a bottom to a tree-reflexive object -/

section
variable {A : Type v} [TreeAlgebra A]

/-- The shape of an element of a tree algebra, chosen classically; `⊥` when the
element is not factorable. -/
noncomputable def shapeOf (x : A) : Shape A :=
  open Classical in
  if x = △ then .leaf
  else if h : ∃ u, x = △ ⬝ u then .stem (Classical.choose h)
  else if h : ∃ u v, x = △ ⬝ u ⬝ v then
    .fork (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else .bot

/-- The element built from a shape, with `⊥` sent to `b`. -/
def shapeC (b : A) : Shape A → A
  | .bot => b
  | .leaf => △
  | .stem u => △ ⬝ u
  | .fork u v => △ ⬝ u ⬝ v

theorem shapeOf_spec (b x : A) :
    (shapeOf x = .bot ∧ ¬ Factorable x) ∨ (shapeOf x ≠ .bot ∧ shapeC b (shapeOf x) = x) := by
  unfold shapeOf
  split
  · rename_i h1; exact .inr ⟨nofun, h1.symm⟩
  split
  · rename_i h2; exact .inr ⟨nofun, (Classical.choose_spec h2).symm⟩
  split
  · rename_i h3
    exact .inr ⟨nofun, (Classical.choose_spec (Classical.choose_spec h3)).symm⟩
  rename_i h1 h2 h3
  exact .inl ⟨rfl, fun h => by rcases h with h | h | h <;> contradiction⟩

theorem shapeOf_bot {x : A} (h : shapeOf x = .bot) : ¬ Factorable x := by
  rcases shapeOf_spec x x with ⟨_, h'⟩ | ⟨h', _⟩
  · exact h'
  · exact absurd h h'

theorem shapeOf_eq {b x : A} (h : shapeOf x ≠ .bot) : shapeC b (shapeOf x) = x := by
  rcases shapeOf_spec b x with ⟨h', _⟩ | ⟨_, h'⟩
  · exact absurd h' h
  · exact h'

theorem shapeOf_shapeC {b : A} (hb : IsBottom b) (s : Shape A) : shapeOf (shapeC b s) = s := by
  have hA : IsNontrivial A := ⟨b, △, fun h => hb.not_factorable (.inl h)⟩
  have hinj : ∀ s s' : Shape A, s ≠ .bot → shapeC b s = shapeC b s' → s = s' := by
    intro s s' hs h
    cases s with
    | bot => exact absurd rfl hs
    | leaf =>
      cases s' with
      | bot => exact absurd (.inl h.symm) hb.not_factorable
      | leaf => rfl
      | stem u' => exact absurd h (leaf_ne_stem hA u')
      | fork u' v' => exact absurd h (leaf_ne_fork hA u' v')
    | stem u =>
      cases s' with
      | bot => exact absurd (.inr (.inl ⟨u, h.symm⟩)) hb.not_factorable
      | leaf => exact absurd h.symm (leaf_ne_stem hA u)
      | stem u' => rw [stem_inj h]
      | fork u' v' => exact absurd h (stem_ne_fork hA u u' v')
    | fork u v =>
      cases s' with
      | bot => exact absurd (.inr (.inr ⟨u, v, h.symm⟩)) hb.not_factorable
      | leaf => exact absurd h.symm (leaf_ne_fork hA u v)
      | stem u' => exact absurd h.symm (stem_ne_fork hA u' u v)
      | fork u' v' => obtain ⟨e1, e2⟩ := fork_inj h; rw [e1, e2]
  cases hs : shapeOf (shapeC b s) with
  | bot =>
    have := shapeOf_bot hs
    cases s with
    | bot => rfl
    | leaf => exact absurd (.inl rfl) this
    | stem u => exact absurd (.inr (.inl ⟨u, rfl⟩)) this
    | fork u v => exact absurd (.inr (.inr ⟨u, v, rfl⟩)) this
  | leaf =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e
  | stem u =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e
  | fork u v =>
    have e := shapeOf_eq (b := b) (x := shapeC b s) (by rw [hs]; nofun)
    rw [hs] at e
    exact hinj _ _ nofun e

theorem shapeOf_ne {b x : A} {s : Shape A} (h : shapeOf x = s) (hs : s ≠ .bot) :
    shapeC b s = x := by
  rw [← h]; exact shapeOf_eq (h ▸ hs)

/-- **A tree algebra with a bottom is a tree-reflexive object**, with its own
leaf and application, and `c ⊥ = b`. -/
noncomputable def ofBottom (b : A) (hb : IsBottom b) : TreeReflexive A where
  c := shapeC b
  d := shapeOf
  dc := shapeOf_shapeC hb
  app := TreeAlgebra.app
  app_eq := by
    intro a z
    rcases hda : shapeOf a with _ | _ | u | ⟨p, y⟩
    · exact hb.app a (shapeOf_bot hda) z
    · rw [← shapeOf_ne (b := b) hda nofun]; rfl
    · rw [← shapeOf_ne (b := b) hda nofun]; rfl
    · rw [← shapeOf_ne (b := b) hda nofun]
      dsimp only
      rcases hdp : shapeOf p with _ | _ | x | ⟨w, x⟩
      · exact hb.fork p (shapeOf_bot hdp) y z
      · rw [← shapeOf_ne (b := b) hdp nofun]; exact ruleK y z
      · rw [← shapeOf_ne (b := b) hdp nofun]; exact ruleS x y z
      · rw [← shapeOf_ne (b := b) hdp nofun]
        dsimp only
        rcases hdz : shapeOf z with _ | _ | u | ⟨u, v⟩
        · exact hb.triage w x y z (shapeOf_bot hdz)
        · rw [← shapeOf_ne (b := b) hdz nofun]; exact ruleLeaf w x y
        · rw [← shapeOf_ne (b := b) hdz nofun]; exact ruleStem w x y u
        · rw [← shapeOf_ne (b := b) hdz nofun]; exact ruleFork w x y u v

theorem ofBottom_honest (b : A) (hb : IsBottom b) : (ofBottom b hb).Honest :=
  fun _ h => shapeOf_eq h

theorem ofBottom_surjective (b : A) (hb : IsBottom b) (hu : ∀ x : A, ¬ Factorable x → x = b) :
    Function.Surjective (ofBottom b hb).c := by
  intro x
  rcases shapeOf_spec b x with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨.bot, (hu x h).symm⟩
  · exact ⟨shapeOf x, h⟩

/-- The tree-algebra structure of `ofBottom b hb` is that of `A`. -/
theorem ofBottom_interp {α : Type w} (b : A) (hb : IsBottom b) (ρ : α → (ofBottom b hb).Carrier) :
    ∀ t : Tm α, Tm.interp ρ t = Tm.interp (A := A) ρ t
  | .L => rfl
  | .V _ => rfl
  | .A f a => by
    have e1 := ofBottom_interp b hb ρ f
    have e2 := ofBottom_interp b hb ρ a
    show TreeAlgebra.app (A := A) (Tm.interp ρ f) (Tm.interp ρ a) = _
    exact e1 ▸ e2 ▸ rfl

end

end TreeReflexive

/-! ### Closed theories of tree-reflexive objects -/

namespace Tm
open TreeAlgebra

theorem subst_closed (σ : Empty → Tm Empty) : ∀ t : Tm Empty, subst σ t = t
  | L => rfl
  | V x => nomatch x
  | f ∙ a => by
    show subst σ f ∙ subst σ a = _
    rw [subst_closed σ f, subst_closed σ a]

/-- Every theory of closed terms is invariant. -/
theorem Theory.invariant_closed (T : Theory Empty) : T.Invariant := by
  intro σ t s h
  rw [subst_closed σ t, subst_closed σ s]
  exact h

/-- A closed theory that is the theory of `B` embeds its term model into `B`. -/
theorem closed_embedding (T : Theory Empty) {B : Type v} [TreeAlgebra B]
    (h : ∀ t s, T.rel t s ↔ Holds B t s) :
    ∃ φ : TreeHom T.Model B, Function.Injective φ.fn ∧
      ∀ t, φ.fn (T.cls t) = interp (nofun : Empty → B) t := by
  have hsat : T.Sat B := fun hts => (h _ _).mp hts
  refine ⟨T.liftHom hsat nofun, ?_, fun _ => rfl⟩
  intro p q hpq
  induction p using Quotient.ind with | _ t =>
  induction q using Quotient.ind with | _ s =>
  apply T.cls_eq.mpr
  apply (h t s).mpr
  intro ρ
  have e : ρ = nofun := funext nofun
  rw [e]
  exact hpq

theorem holds_ofBottom_iff (T : Theory Empty) (b : T.Model) (hb : IsBottom b) (t s : Tm Empty) :
    T.rel t s ↔ Holds (TreeReflexive.ofBottom b hb).Carrier t s := by
  rw [← T.holds_model_iff T.invariant_closed]
  constructor
  · intro h ρ
    exact (TreeReflexive.ofBottom_interp b hb ρ t).trans
      ((h ρ).trans (TreeReflexive.ofBottom_interp b hb ρ s).symm)
  · intro h ρ
    exact (TreeReflexive.ofBottom_interp b hb ρ t).symm.trans
      ((h ρ).trans (TreeReflexive.ofBottom_interp b hb ρ s))

/-- **Closed theories of honest tree-reflexive objects.** A theory of closed
terms is the theory of an honest tree-reflexive object exactly when its term
model has a bottom. -/
theorem closed_honest_iff (T : Theory Empty) :
    (∃ (U : Type) (R : TreeReflexive U), R.Honest ∧ ∀ t s, T.rel t s ↔ Holds R.Carrier t s)
      ↔ ∃ b : T.Model, IsBottom b := by
  constructor
  · rintro ⟨U, R, hR, h⟩
    obtain ⟨φ, hφ, hφc⟩ := closed_embedding T h
    refine ⟨T.cls (omega ∙ L), R.isBottom_of_embedding hR φ hφ _ ?_⟩
    rw [hφc]
    exact omega_app_tr R _ L
  · rintro ⟨b, hb⟩
    exact ⟨T.Model, TreeReflexive.ofBottom b hb, TreeReflexive.ofBottom_honest b hb,
      holds_ofBottom_iff T b hb⟩

/-- **Closed theories of bijective tree-reflexive objects.** A theory of closed
terms is the theory of a tree-reflexive object with surjective (hence
bijective) structure map exactly when its term model has a bottom that is its
only element outside the three shapes. -/
theorem closed_bijective_iff (T : Theory Empty) :
    (∃ (U : Type) (R : TreeReflexive U), Function.Surjective R.c ∧
        ∀ t s, T.rel t s ↔ Holds R.Carrier t s)
      ↔ ∃ b : T.Model, IsBottom b ∧ ∀ x : T.Model, ¬ Factorable x → x = b := by
  constructor
  · rintro ⟨U, R, hs, h⟩
    obtain ⟨φ, hφ, hφc⟩ := closed_embedding T h
    have hb : φ.fn (T.cls (omega ∙ L)) = R.cC .bot := by rw [hφc]; exact omega_app_tr R _ L
    refine ⟨T.cls (omega ∙ L),
      R.isBottom_of_embedding (R.honest_of_surjective hs) φ hφ _ hb, ?_⟩
    intro x hx
    apply hφ
    rw [hb]
    exact R.eq_bot_of_surjective hs (fun h' => hx (factorable_of_injective φ hφ h'))
  · rintro ⟨b, hb, hu⟩
    exact ⟨T.Model, TreeReflexive.ofBottom b hb, TreeReflexive.ofBottom_surjective b hb hu,
      holds_ofBottom_iff T b hb⟩

/-- The theory of a tree-reflexive object is consistent. -/
theorem tr_consistent {α : Type u} {U : Type v} (R : TreeReflexive U) :
    ¬ Holds R.Carrier (L : Tm α) (L ∙ L) := by
  intro h
  have e : R.cC .leaf = R.cC (.stem (R.cC .leaf)) :=
    (h (fun _ => R.cC .leaf)).trans (R.stem_eq _)
  cases R.cC_injective e

/-- In a tree-reflexive object with surjective structure map, the divergent
term is `⊥` and is strict: `Ω = Ω a`. -/
theorem holds_omega_strict {α : Type u} {U : Type v} (R : TreeReflexive U)
    (hs : Function.Surjective R.c) (a : Tm α) :
    Holds R.Carrier (omega : Tm α) (omega ∙ a) := by
  intro ρ
  rw [omega_app_tr, interp_omega]
  have e := R.cC_dC_of_surjective hs (fix swap)
  rw [R.d_fix_swap] at e
  exact e.symm

/-- **The lazy-tree theory of closed terms is the theory of a bijective
tree-reflexive object**, the lazy trees. -/
theorem bt_closed_lazy (t s : Tm Empty) :
    BTeq t s ↔ Holds Lazy.treeReflexive.Carrier t s := by
  have key : ∀ (ρ : Empty → Lazy.treeReflexive.Carrier) (t : Tm Empty),
      interp ρ t = den t := by
    intro ρ t
    induction t with
    | L => rfl
    | V x => exact nomatch x
    | A f a ihf iha =>
      show Lazy.app _ _ = Lazy.app _ _
      rw [ihf, iha]
      rfl
  constructor
  · intro h ρ
    rw [key, key]
    exact (den_eq_iff t s).mpr h
  · intro h
    have := h nofun
    rw [key, key] at this
    exact (den_eq_iff t s).mp this

/-- Hence the closed term model modulo the lazy-tree theory has a bottom, and it
is its only element outside the three shapes. -/
theorem bt_closed_bottom :
    ∃ b : (btTheory Empty).Model, IsBottom b ∧
      ∀ x : (btTheory Empty).Model, ¬ Factorable x → x = b :=
  (closed_bijective_iff (btTheory Empty)).mp
    ⟨Lazy, Lazy.treeReflexive, Lazy.c_surjective, bt_closed_lazy⟩

end Tm

end TreeCalculus
