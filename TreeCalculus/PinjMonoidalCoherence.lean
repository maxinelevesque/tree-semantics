/-
# Coherence of the disjoint-sum tensor on partial injections

**`assoc_naturality`**, **`left_naturality`**, **`right_naturality`** and
**`swap_naturality`** prove naturality for arbitrary partial injections.
**`pentagon`**, **`triangle`**, **`hexagon`** and **`hexagon_reverse`**
prove the coherence diagrams, in execution order. The associator and
unitors have their daggers as two-sided inverses; symmetry is involutive.
The tensor is W1's disjoint sum, with `Empty` as unit.

The equations use the symmetric specialization of Joyal--Street--Verity,
"Traced monoidal categories" (1996), section 2, with every associativity
transport explicit rather than suppressed by strictness.

Not proved here. Packaging of the trace laws is in `PinjMonoidal`.
No Mathlib category instance, Int construction, exponential functor or
linear combinatory algebra is constructed in this module.
-/
import TreeCalculus.PinjTrace

namespace TreeCalculus.Pinj.Monoidal

universe u v w z s t

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- Right unitor, using W1's inverse-oriented right unit map. -/
def rightUnit (A : Type u) : Map (A ⊕ Empty) A := dagger (emptyIn A)

/-- The total function whose graph is the sum symmetry. -/
def swapTag {X : Type u} {Y : Type v} : X ⊕ Y → Y ⊕ X
  | .inl x => .inr x
  | .inr y => .inl y

/-- The total function whose graph is the left unitor. -/
def leftTag {X : Type u} : Empty ⊕ X → X
  | .inl e => nomatch e
  | .inr x => x

/-- The total function whose graph is the right unitor. -/
def rightTag {X : Type u} : X ⊕ Empty → X
  | .inl x => x
  | .inr e => nomatch e

/-- A map is precisely the graph of the displayed total function. -/
def Graph (f : Map A B) (e : A → B) : Prop := ∀ x y, f.rel x y ↔ e x = y

/-- Composition of total graphs is the graph of function composition. -/
theorem graph_comp {f : Map A B} {g : Map B C} {e : A → B} {r : B → C}
    (hf : Graph f e) (hg : Graph g r) : Graph (comp f g) (fun x => r (e x)) := by
  intro x y
  constructor
  · rintro ⟨b, hb, hc⟩
    have eb := (hf x b).mp hb
    subst b
    exact (hg _ _).mp hc
  · intro h
    exact ⟨e x, (hf _ _).mpr rfl, (hg _ _).mpr h⟩

/-- Tensor of total graphs is the graph of the sum of functions. -/
theorem graph_sum {f : Map A B} {g : Map C D} {e : A → B} {r : C → D}
    (hf : Graph f e) (hg : Graph g r) :
    Graph (sum f g) (fun x => match x with | .inl a => .inl (e a) | .inr c => .inr (r c)) := by
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => exact by simpa only [sum, Sum.inl.injEq] using hf a b
    | inr d => simp [sum]
  | inr c =>
    cases y with
    | inl b => simp [sum]
    | inr d => exact by simpa only [sum, Sum.inr.injEq] using hg c d

theorem graph_id : Graph (id A) (fun x => x) := fun _ _ => Iff.rfl

theorem graph_assoc : Graph (sumAssoc A B C) assocTag := fun _ _ => Iff.rfl

theorem graph_swap : Graph (sumSwap A B) swapTag := fun _ _ => Iff.rfl

theorem graph_left : Graph (sumUnit A) leftTag := fun _ _ => Iff.rfl

theorem graph_right : Graph (rightUnit A) rightTag := by
  intro x y
  cases x with
  | inl a =>
    change Sum.inl y = Sum.inl a ↔ a = y
    simp only [Sum.inl.injEq, eq_comm]
  | inr e => cases e

/-- Equality of total graphs reduces to equality of their functions. -/
theorem graph_ext {f g : Map A B} {e r : A → B}
    (hf : Graph f e) (hg : Graph g r) (h : ∀ x, e x = r x) : f = g :=
  by
    apply ext
    intro x y
    rw [hf x y, hg x y, h x]

/-- Precomposition with a total graph is substitution at the input. -/
theorem graph_pre {f : Map A B} {e : A → B} (hf : Graph f e) (g : Map B C) (x y) :
    (comp f g).rel x y ↔ g.rel (e x) y := by
  constructor
  · rintro ⟨b, hb, hg⟩
    have eb := (hf x b).mp hb
    subst b
    exact hg
  · intro h
    exact ⟨e x, (hf _ _).mpr rfl, h⟩

/-- Postcomposition with an injective total graph reflects its specified output. -/
theorem graph_post {g : Map B C} {e : B → C} (hg : Graph g e)
    (f : Map A B) (x y) : (comp f g).rel x (e y) ↔ f.rel x y := by
  constructor
  · rintro ⟨b, hb, he⟩
    have eb := g.injective he ((hg _ _).mpr rfl)
    subst b
    exact hb
  · intro h
    exact ⟨y, h, (hg _ _).mpr rfl⟩

/-- Naturality of reassociation for arbitrary, possibly partial, maps. -/
theorem assoc_naturality {A' : Type z} {B' : Type s} {C' : Type t}
    (f : Map A A') (g : Map B B') (h : Map C C') :
    comp (sum (sum f g) h) (sumAssoc A' B' C') =
      comp (sumAssoc A B C) (sum f (sum g h)) := by
  apply ext
  intro x y
  rcases y with (a | (b | c))
  · have hp : (comp (sum (sum f g) h) (sumAssoc A' B' C')).rel x (.inl a) ↔
        (sum (sum f g) h).rel x (.inl (.inl a)) :=
      graph_post graph_assoc _ x (.inl (.inl a))
    rw [hp, graph_pre graph_assoc]
    rcases x with ((x | x) | x) <;> rfl
  · have hp : (comp (sum (sum f g) h) (sumAssoc A' B' C')).rel x (.inr (.inl b)) ↔
        (sum (sum f g) h).rel x (.inl (.inr b)) :=
      graph_post graph_assoc _ x (.inl (.inr b))
    rw [hp, graph_pre graph_assoc]
    rcases x with ((x | x) | x) <;> rfl
  · have hp : (comp (sum (sum f g) h) (sumAssoc A' B' C')).rel x (.inr (.inr c)) ↔
        (sum (sum f g) h).rel x (.inr c) :=
      graph_post graph_assoc _ x (.inr c)
    rw [hp, graph_pre graph_assoc]
    rcases x with ((x | x) | x) <;> rfl

/-- Naturality of the left unitor. -/
theorem left_naturality (f : Map A B) :
    comp (sum (id Empty) f) (sumUnit B) = comp (sumUnit A) f := by
  apply ext
  intro x y
  have hp : (comp (sum (id Empty) f) (sumUnit B)).rel x y ↔
      (sum (id Empty) f).rel x (.inr y) := graph_post graph_left _ x (.inr y)
  rw [hp, graph_pre graph_left]
  cases x with
  | inl e => cases e
  | inr a => rfl

/-- Naturality of the right unitor. -/
theorem right_naturality (f : Map A B) :
    comp (sum f (id Empty)) (rightUnit B) = comp (rightUnit A) f := by
  apply ext
  intro x y
  have hp : (comp (sum f (id Empty)) (rightUnit B)).rel x y ↔
      (sum f (id Empty)).rel x (.inl y) := graph_post graph_right _ x (.inl y)
  rw [hp, graph_pre graph_right]
  cases x with
  | inl a => rfl
  | inr e => cases e

/-- Naturality of symmetry. -/
theorem swap_naturality (f : Map A B) (g : Map C D) :
    comp (sum f g) (sumSwap B D) = comp (sumSwap A C) (sum g f) := by
  apply ext
  intro x y
  cases y with
  | inl d =>
    have hp : (comp (sum f g) (sumSwap B D)).rel x (.inl d) ↔
        (sum f g).rel x (.inr d) := graph_post graph_swap _ x (.inr d)
    rw [hp, graph_pre graph_swap]
    cases x <;> rfl
  | inr b =>
    have hp : (comp (sum f g) (sumSwap B D)).rel x (.inr b) ↔
        (sum f g).rel x (.inl b) := graph_post graph_swap _ x (.inl b)
    rw [hp, graph_pre graph_swap]
    cases x <;> rfl

/-- The two-edge and three-edge reassociation paths agree. -/
theorem pentagon (A : Type u) (B : Type v) (C : Type w) (D : Type z) :
    comp (sumAssoc (A ⊕ B) C D) (sumAssoc A B (C ⊕ D)) =
      comp (comp (sum (sumAssoc A B C) (id D)) (sumAssoc A (B ⊕ C) D))
        (sum (id A) (sumAssoc B C D)) := by
  refine graph_ext (graph_comp graph_assoc graph_assoc)
    (graph_comp (graph_comp (graph_sum graph_assoc graph_id) graph_assoc)
      (graph_sum graph_id graph_assoc)) ?_
  intro x
  rcases x with (((a | b) | c) | d) <;> rfl

/-- Reassociating past the unit agrees with removing it on the left edge. -/
theorem triangle (A : Type u) (B : Type v) :
    comp (sumAssoc A Empty B) (sum (id A) (sumUnit B)) =
      sum (rightUnit A) (id B) := by
  refine graph_ext (graph_comp graph_assoc (graph_sum graph_id graph_left))
    (graph_sum graph_right graph_id) ?_
  intro x
  rcases x with ((a | e) | b)
  · rfl
  · cases e
  · rfl

/-- The forward braiding hexagon, with all associators displayed. -/
theorem hexagon (A : Type u) (B : Type v) (C : Type w) :
    comp (comp (sumAssoc A B C) (sumSwap A (B ⊕ C))) (sumAssoc B C A) =
      comp (comp (sum (sumSwap A B) (id C)) (sumAssoc B A C))
        (sum (id B) (sumSwap A C)) := by
  refine graph_ext (graph_comp (graph_comp graph_assoc graph_swap) graph_assoc)
    (graph_comp (graph_comp (graph_sum graph_swap graph_id) graph_assoc)
      (graph_sum graph_id graph_swap)) ?_
  intro x
  rcases x with ((a | b) | c) <;> rfl

/-- The inverse associator's underlying total function. -/
def unassocTag {X : Type u} {Y : Type v} {Z : Type w} :
    X ⊕ (Y ⊕ Z) → (X ⊕ Y) ⊕ Z
  | .inl x => .inl (.inl x)
  | .inr (.inl y) => .inl (.inr y)
  | .inr (.inr z) => .inr z

theorem graph_unassoc : Graph (dagger (sumAssoc A B C)) unassocTag := by
  intro x y
  rcases x with (a | (b | c)) <;> rcases y with ((a | b) | c) <;>
    simp [dagger, sumAssoc, ofBijection, ofInjection, unassocTag, eq_comm]

/-- The other braiding hexagon, oriented from left-associated inputs. -/
theorem hexagon_reverse (A : Type u) (B : Type v) (C : Type w) :
    comp (sumSwap (A ⊕ B) C) (dagger (sumAssoc C A B)) =
      comp (comp (comp (sumAssoc A B C) (sum (id A) (sumSwap B C)))
        (dagger (sumAssoc A C B))) (sum (sumSwap A C) (id B)) := by
  refine graph_ext (graph_comp graph_swap graph_unassoc)
    (graph_comp (graph_comp (graph_comp graph_assoc (graph_sum graph_id graph_swap))
      graph_unassoc) (graph_sum graph_swap graph_id)) ?_
  intro x
  rcases x with ((a | b) | c) <;> rfl

/-- Every total graph is a split injection into its image. -/
theorem graph_retract {f : Map A B} {e : A → B} (hf : Graph f e) :
    comp f (dagger f) = id A := by
  apply ext
  intro x y
  constructor
  · rintro ⟨b, hb, hc⟩
    exact f.injective hb hc
  · intro h
    subst y
    exact ⟨e x, (hf _ _).mpr rfl, (hf _ _).mpr rfl⟩

/-- A surjective total graph also has a right inverse given by dagger. -/
theorem graph_inverse {f : Map A B} {e : A → B} (hf : Graph f e)
    (r : B → A) (hr : ∀ y, e (r y) = y) : comp (dagger f) f = id B := by
  apply ext
  intro x y
  constructor
  · rintro ⟨a, ha, hb⟩
    exact f.functional ha hb
  · intro h
    subst y
    exact ⟨r x, (hf _ _).mpr (hr x), (hf _ _).mpr (hr x)⟩

/-- Associators are isomorphisms with dagger inverse (both equations). -/
theorem assoc_inverse (A : Type u) (B : Type v) (C : Type w) :
    comp (sumAssoc A B C) (dagger (sumAssoc A B C)) = id ((A ⊕ B) ⊕ C) ∧
    comp (dagger (sumAssoc A B C)) (sumAssoc A B C) = id (A ⊕ (B ⊕ C)) :=
    ⟨graph_retract graph_assoc, graph_inverse graph_assoc unassocTag
    (by intro x; rcases x with (a | (b | c)) <;> rfl)⟩

/-- Left unitors are isomorphisms with dagger inverse (both equations). -/
theorem left_inverse (A : Type u) :
    comp (sumUnit A) (dagger (sumUnit A)) = id (Empty ⊕ A) ∧
    comp (dagger (sumUnit A)) (sumUnit A) = id A :=
  ⟨graph_retract graph_left, graph_inverse graph_left Sum.inr (fun _ => rfl)⟩

/-- Right unitors are isomorphisms with dagger inverse (both equations). -/
theorem right_inverse (A : Type u) :
    comp (rightUnit A) (dagger (rightUnit A)) = id (A ⊕ Empty) ∧
    comp (dagger (rightUnit A)) (rightUnit A) = id A :=
  ⟨graph_retract graph_right, graph_inverse graph_right Sum.inl (fun _ => rfl)⟩

/-- The disjoint-sum symmetry is involutive. -/
theorem symmetry (A : Type u) (B : Type v) :
    comp (sumSwap A B) (sumSwap B A) = id (A ⊕ B) := sumSwap_inverse

end TreeCalculus.Pinj.Monoidal
