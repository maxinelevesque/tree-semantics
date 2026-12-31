/-
# Partial injections and the tree reflexive object

A partial injection `Map A B` is a functional, injective relation, with no
choice of a decision procedure for its domain. **`ext`** identifies maps with
the same graph. **`comp_assoc`**, `id_comp`, and `comp_id` give the category
laws; **`dagger_comp`** and `dagger_dagger` give reversal. `sum` and `prod`
are the two tensor operations, with explicit associators, unitors and swaps.

**`treeShape`** is the total, two-sided bijection between trees and
`Unit ⊕ (Tree ⊕ (Tree × Tree))`. **`treeSum_retract`** and
**`treeProd_retract`** say that the tagged sum encoding and fork encoding
have their daggers as partial left inverses. These are retractions in partial
injections, not total decoding functions on all trees.

Not proved here. An abstract symmetric monoidal category interface and its
coherence diagrams, the Int construction, exponentials, a GoI situation, or
an LCA. Execution and the connection to reversible programs are in
`PinjTrace`; the comparison with interaction-net wire composition must later
identify its interface paths with execution paths.
-/
import TreeCalculus.Algebra

namespace TreeCalculus.Pinj

universe u v w z s t

/-- A functional, injective relation, allowing an undecidable partial domain. -/
structure Map (A : Type u) (B : Type v) where
  rel : A → B → Prop
  functional : ∀ {a b c}, rel a b → rel a c → b = c
  injective : ∀ {a c b}, rel a b → rel c b → a = c

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- Partial injections are equal exactly when their graphs agree. -/
theorem ext {f g : Map A B} (h : ∀ a b, f.rel a b ↔ g.rel a b) : f = g := by
  cases f with
  | mk r rf ri =>
    cases g with
    | mk s sf si =>
      have e : r = s := funext fun a => funext fun b => propext (h a b)
      cases e
      rfl

/-- Identity partial injection, total on its source. -/
def id (A : Type u) : Map A A where
  rel a b := a = b
  functional h k := h.symm.trans k
  injective h k := h.trans k.symm

/-- `comp f g` runs `f` first and then `g`. -/
def comp (f : Map A B) (g : Map B C) : Map A C where
  rel a c := ∃ b, f.rel a b ∧ g.rel b c
  functional := by
    rintro a c d ⟨b, hab, hbc⟩ ⟨b', hab', hbd⟩
    have e := f.functional hab hab'
    subst b'
    exact g.functional hbc hbd
  injective := by
    rintro a a' c ⟨b, hab, hbc⟩ ⟨b', hab', hbc'⟩
    have e := g.injective hbc hbc'
    subst b'
    exact f.injective hab hab'

/-- Dagger is relational converse, so it requires no choice. -/
def dagger (f : Map A B) : Map B A where
  rel b a := f.rel a b
  functional := f.injective
  injective := f.functional

@[simp] theorem id_rel (a b : A) : (id A).rel a b ↔ a = b := Iff.rfl
@[simp] theorem comp_rel (f : Map A B) (g : Map B C) (a c) :
    (comp f g).rel a c ↔ ∃ b, f.rel a b ∧ g.rel b c := Iff.rfl
@[simp] theorem dagger_rel (f : Map A B) (b a) :
    (dagger f).rel b a ↔ f.rel a b := Iff.rfl

/-- The identity before a map leaves its graph unchanged. -/
@[simp] theorem id_comp (f : Map A B) : comp (id A) f = f := by
  apply ext
  intro a b
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h
  · intro h
    exact ⟨a, rfl, h⟩

/-- The identity after a map leaves its graph unchanged. -/
@[simp] theorem comp_id (f : Map A B) : comp f (id B) = f := by
  apply ext
  intro a b
  constructor
  · rintro ⟨_, h, rfl⟩
    exact h
  · intro h
    exact ⟨b, h, rfl⟩

/-- Associativity, in execution order. -/
theorem comp_assoc (f : Map A B) (g : Map B C) (h : Map C D) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext
  intro a d
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩
    exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, c, hbc, hcd⟩
    exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩

/-- Reversing twice restores the original partial injection. -/
@[simp] theorem dagger_dagger (f : Map A B) : dagger (dagger f) = f := rfl
/-- Identity is self-adjoint. -/
@[simp] theorem dagger_id : dagger (id A) = id A := by
  apply ext
  exact fun _ _ => eq_comm

/-- Reversal reverses composition order. -/
@[simp] theorem dagger_comp (f : Map A B) (g : Map B C) :
    dagger (comp f g) = comp (dagger g) (dagger f) := by
  apply ext
  intro c a
  exact ⟨fun ⟨b, h, k⟩ => ⟨b, k, h⟩, fun ⟨b, k, h⟩ => ⟨b, h, k⟩⟩

/-- A partial involution is a partial injection equal to its converse. -/
def IsInvolution (f : Map A A) : Prop := dagger f = f

/-- Graph of a total injective function; the inverse may remain partial. -/
def ofInjection (e : A → B) (he : ∀ {a b}, e a = e b → a = b) : Map A B where
  rel a b := e a = b
  functional h k := h.symm.trans k
  injective h k := he (h.trans k.symm)

/-- A two-sided inverse supplies an injective function, constructively. -/
def ofBijection (e : A → B) (r : B → A)
    (left : ∀ a, r (e a) = a) (_right : ∀ b, e (r b) = b) : Map A B :=
  ofInjection e (fun {a b} h => (left a).symm.trans ((congrArg r h).trans (left b)))

/-- Totality is a property of the graph, separate from computability. -/
def Total (f : Map A B) : Prop := ∀ a, ∃ b, f.rel a b

@[simp] theorem ofInjection_total (e : A → B) (he) : Total (ofInjection e he) :=
  fun a => ⟨e a, rfl⟩

/-- Every injection has a partial left inverse, given by its dagger. -/
theorem injection_retract (e : A → B) (he) :
    comp (ofInjection e he) (dagger (ofInjection e he)) = id A := by
  apply ext
  intro a b
  constructor
  · rintro ⟨c, h, k⟩
    exact he (h.trans k.symm)
  · intro h
    subst b
    exact ⟨e a, rfl, rfl⟩

/-- A bijection is total in the reverse direction too. -/
theorem bijection_dagger_total (e : A → B) (r : B → A) (hl) (hr) :
    Total (dagger (ofBijection e r hl hr)) := fun b => ⟨r b, hr b⟩

/-- Both compositions of a bijection with its dagger are identities. -/
theorem bijection_inverse (e : A → B) (r : B → A) (hl) (hr) :
    comp (dagger (ofBijection e r hl hr)) (ofBijection e r hl hr) = id B := by
  apply ext
  intro a b
  constructor
  · rintro ⟨c, h, k⟩
    exact h.symm.trans k
  · intro h
    subst b
    exact ⟨r a, hr a, hr a⟩

/-- Disjoint sum tensor on partial injections. -/
def sum (f : Map A B) (g : Map C D) : Map (A ⊕ C) (B ⊕ D) where
  rel x y := match x, y with
    | .inl a, .inl b => f.rel a b
    | .inr c, .inr d => g.rel c d
    | _, _ => False
  functional := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp_all
    · exact f.functional h k
    · exact g.functional h k
  injective := by
    intro x y z h k
    cases x <;> cases y <;> cases z <;> simp_all
    · exact f.injective h k
    · exact g.injective h k

/-- Product tensor on partial injections. -/
def prod (f : Map A B) (g : Map C D) : Map (A × C) (B × D) where
  rel x y := f.rel x.1 y.1 ∧ g.rel x.2 y.2
  functional h k := Prod.ext (f.functional h.1 k.1) (g.functional h.2 k.2)
  injective h k := Prod.ext (f.injective h.1 k.1) (g.injective h.2 k.2)

@[simp] theorem sum_id : sum (id A) (id B) = id (A ⊕ B) := by
  apply ext
  intro x y
  cases x <;> cases y <;> simp [sum, id]

@[simp] theorem prod_id : prod (id A) (id B) = id (A × B) := by
  apply ext
  intro x y
  simp [prod, id, Prod.ext_iff]

@[simp] theorem dagger_sum (f : Map A B) (g : Map C D) :
    dagger (sum f g) = sum (dagger f) (dagger g) := by
  apply ext
  intro x y
  cases x <;> cases y <;> rfl

@[simp] theorem dagger_prod (f : Map A B) (g : Map C D) :
    dagger (prod f g) = prod (dagger f) (dagger g) := rfl

/-- Sum preserves composition in both arguments. -/
theorem sum_comp {E : Type s} {F : Type t}
    (f : Map A B) (g : Map B C) (h : Map D E) (k : Map E F) :
    comp (sum f h) (sum g k) = sum (comp f g) (comp h k) := by
  apply ext
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl c =>
      constructor
      · rintro ⟨z, hz, hz'⟩
        cases z with
        | inl b => exact ⟨b, hz, hz'⟩
        | inr e => exact False.elim hz
      · rintro ⟨b, h₁, h₂⟩
        exact ⟨.inl b, h₁, h₂⟩
    | inr d =>
      constructor
      · rintro ⟨z, hz, hz'⟩
        cases z with
        | inl b => exact False.elim hz'
        | inr e => exact False.elim hz
      · exact False.elim
  | inr d =>
    cases y with
    | inl c =>
      constructor
      · rintro ⟨z, hz, hz'⟩
        cases z with
        | inl b => exact False.elim hz
        | inr e => exact False.elim hz'
      · exact False.elim
    | inr e =>
      constructor
      · rintro ⟨z, hz, hz'⟩
        cases z with
        | inl b => exact False.elim hz
        | inr d => exact ⟨d, hz, hz'⟩
      · rintro ⟨b, h₁, h₂⟩
        exact ⟨.inr b, h₁, h₂⟩

/-- Product preserves composition in both arguments. -/
theorem prod_comp {E : Type s} {F : Type t}
    (f : Map A B) (g : Map B C) (h : Map D E) (k : Map E F) :
    comp (prod f h) (prod g k) = prod (comp f g) (comp h k) := by
  apply ext
  intro x y
  constructor
  · rintro ⟨⟨b, e⟩, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨b, h₁, h₃⟩, ⟨e, h₂, h₄⟩⟩
  · rintro ⟨⟨b, h₁, h₃⟩, ⟨e, h₂, h₄⟩⟩
    exact ⟨(b, e), ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩

/-- Swap for the sum tensor, also used in the yanking law. -/
def sumSwap (A : Type u) (B : Type v) : Map (A ⊕ B) (B ⊕ A) :=
  ofBijection (fun x => match x with | .inl a => .inr a | .inr b => .inl b)
    (fun x => match x with | .inl b => .inr b | .inr a => .inl a)
    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl)

/-- Associator `((A ⊕ B) ⊕ C) → (A ⊕ (B ⊕ C))`. -/
def sumAssoc (A : Type u) (B : Type v) (C : Type w) :
    Map ((A ⊕ B) ⊕ C) (A ⊕ (B ⊕ C)) :=
  ofBijection
    (fun x => match x with
      | .inl (.inl a) => .inl a | .inl (.inr b) => .inr (.inl b) | .inr c => .inr (.inr c))
    (fun x => match x with
      | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr c) => .inr c)
    (by intro x; rcases x with ((a | b) | c) <;> rfl)
    (by intro x; rcases x with (a | (b | c)) <;> rfl)

/-- Left sum unitor; the right unitor is obtained with `sumSwap`. -/
def sumUnit (A : Type u) : Map (Empty ⊕ A) A :=
  ofBijection (fun x => match x with | .inl e => nomatch e | .inr a => a)
    Sum.inr (by intro x; cases x with | inl e => cases e | inr a => rfl) (fun _ => rfl)

/-- Exchange the second and third tags while fixing the first. This is the
canonical transport used in the superposing equation for the sum trace. -/
def sumShuffle (A : Type u) (B : Type v) (C : Type w) :
    Map ((A ⊕ B) ⊕ C) ((A ⊕ C) ⊕ B) :=
  comp (sumAssoc A B C)
    (comp (sum (id A) (sumSwap B C)) (dagger (sumAssoc A C B)))

/-- Product symmetry. -/
def prodSwap (A : Type u) (B : Type v) : Map (A × B) (B × A) :=
  ofBijection (fun x => (x.2, x.1)) (fun x => (x.2, x.1))
    (fun _ => rfl) (fun _ => rfl)

/-- Product associator. -/
def prodAssoc (A : Type u) (B : Type v) (C : Type w) :
    Map ((A × B) × C) (A × (B × C)) :=
  ofBijection (fun x => (x.1.1, x.1.2, x.2)) (fun x => ((x.1, x.2.1), x.2.2))
    (fun _ => rfl) (fun _ => rfl)

/-- Left product unitor, with `Unit` as tensor unit. -/
def prodUnit (A : Type u) : Map (Unit × A) A :=
  ofBijection Prod.snd (fun a => ((), a)) (by intro ⟨u, a⟩; cases u; rfl) (fun _ => rfl)

@[simp] theorem sumSwap_inverse : comp (sumSwap A B) (sumSwap B A) = id (A ⊕ B) := by
  apply ext
  intro x y
  cases x <;> cases y <;> simp [sumSwap, ofBijection, ofInjection, comp, id]

@[simp] theorem prodSwap_inverse : comp (prodSwap A B) (prodSwap B A) = id (A × B) := by
  apply ext
  intro x y
  constructor
  · rintro ⟨z, h, k⟩
    have e := congrArg (fun p : B × A => (p.2, p.1)) h
    exact e.trans k
  · intro h
    subst y
    exact ⟨(x.2, x.1), rfl, rfl⟩

/-- Decode the three possible tree root shapes. -/
def treeUnfold : Tree → Unit ⊕ (Tree ⊕ (Tree × Tree))
  | .leaf => .inl ()
  | .stem t => .inr (.inl t)
  | .fork s t => .inr (.inr (s, t))

/-- Build a tree from its root shape. -/
def treeFold : Unit ⊕ (Tree ⊕ (Tree × Tree)) → Tree
  | .inl _ => .leaf
  | .inr (.inl t) => .stem t
  | .inr (.inr (s, t)) => .fork s t

@[simp] theorem treeFold_unfold (t : Tree) : treeFold (treeUnfold t) = t := by
  cases t <;> rfl

/-- Unfolding preserves the complete tree, so it is injective. -/
theorem treeUnfold_injective {a b : Tree} (h : treeUnfold a = treeUnfold b) : a = b :=
  (treeFold_unfold a).symm.trans ((congrArg treeFold h).trans (treeFold_unfold b))

@[simp] theorem treeUnfold_fold (s : Unit ⊕ (Tree ⊕ (Tree × Tree))) :
    treeUnfold (treeFold s) = s := by
  rcases s with (u | t)
  · cases u; rfl
  · cases t <;> rfl

/-- The total tree shape isomorphism, oriented from trees to root shapes. -/
def treeShape : Map Tree (Unit ⊕ (Tree ⊕ (Tree × Tree))) :=
  ofBijection treeUnfold treeFold treeFold_unfold treeUnfold_fold

/-- Both directions of the tree shape isomorphism are total. -/
theorem treeShape_total : Total treeShape ∧ Total (dagger treeShape) :=
  ⟨ofInjection_total treeUnfold treeUnfold_injective,
    bijection_dagger_total treeUnfold treeFold treeFold_unfold treeUnfold_fold⟩

/-- Folding after unfolding is the identity partial injection. -/
theorem treeShape_retract : comp treeShape (dagger treeShape) = id Tree :=
  injection_retract treeUnfold treeUnfold_injective

/-- Unfolding after folding is the identity on root shapes. -/
theorem treeShape_inverse :
    comp (dagger treeShape) treeShape = id (Unit ⊕ (Tree ⊕ (Tree × Tree))) :=
  bijection_inverse treeUnfold treeFold treeFold_unfold treeUnfold_fold

/-- Disjoint tags: stems on the left, leaf-headed forks on the right. -/
def treeSumCode : Tree ⊕ Tree → Tree
  | .inl t => .stem t
  | .inr t => .fork .leaf t

theorem treeSumCode_injective {s t} (h : treeSumCode s = treeSumCode t) : s = t := by
  cases s <;> cases t <;> simp_all [treeSumCode]

/-- The disjoint sum of two copies of trees embeds into trees. -/
def treeSum : Map (Tree ⊕ Tree) Tree := ofInjection treeSumCode treeSumCode_injective

/-- Ordered pairs embed as forks. -/
def treeProd : Map (Tree × Tree) Tree :=
  ofInjection (fun p => .fork p.1 p.2) (by intro ⟨a, b⟩ ⟨c, d⟩ h; cases h; rfl)

/-- Sum encoding followed by its partial decoder is identity. -/
theorem treeSum_retract : comp treeSum (dagger treeSum) = id (Tree ⊕ Tree) :=
  injection_retract _ _

/-- Product encoding followed by its partial decoder is identity. -/
theorem treeProd_retract : comp treeProd (dagger treeProd) = id (Tree × Tree) :=
  injection_retract _ _

end TreeCalculus.Pinj
