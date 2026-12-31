/-
# The four exponential retractions of partial-injection GoI

**`dig`**, **`der`**, **`con`** and **`weak`** are the embeddings
`TT A → T A`, `A → T A`, `T A ⊕ T A → T A` and `Empty → T A`.
Their projections are relational converses. Naturality is for every partial
injection in both directions; tensor and unit compatibility are explicit.
**`exponentialRetractions`** packages every equation.

The choices are those of Abramsky--Haghverdi--Scott (2002), Definition 4.1
and Proposition 5.2, and Haghverdi--Scott (2006), Definition 2 and Example 8:
Cantor pairing for digging, the fixed copy zero for dereliction, even/odd
copies for contraction, and the empty map for weakening. These are
retractions, without extra comonad or comonoid equations.

Not proved here. The Int construction and the LCA theorem of AHS02
Proposition 4.2 are not formalized by these retractions alone. No LCA or
PCA is claimed. The subsequent application module proves a scoped subset
of the combinator equations.
-/
import TreeCalculus.PinjLcaBang

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- Flatten two copy indices using the frozen Cantor injection. -/
def digCode (p : bangObj (bangObj A)) : bangObj A :=
  (TreeCalculus.Gat.ginPair p.1 p.2.1, p.2.2)

theorem digCode_injective {x y : bangObj (bangObj A)}
    (h : digCode x = digCode y) : x = y := by
  have hn := TreeCalculus.Gat.ginPair_inj (congrArg Prod.fst h)
  have ha := congrArg (fun p : bangObj A => p.2) h
  exact Prod.ext hn.1 (Prod.ext hn.2 ha)

/-- The `TT ◁ T` embedding of AHS02 Definition 4.1. -/
def dig (A : Type u) : Map (bangObj (bangObj A)) (bangObj A) :=
  ofInjection digCode digCode_injective

/-- The `Id ◁ T` embedding selects copy zero. -/
def der (A : Type u) : Map A (bangObj A) :=
  ofInjection (fun a => (0, a)) (fun h => congrArg Prod.snd h)

/-- Encode the tag in the parity of the copy index. -/
def conCode : bangObj A ⊕ bangObj A → bangObj A
  | .inl (n, a) => (2 * n, a)
  | .inr (n, a) => (2 * n + 1, a)

theorem conCode_injective {x y : bangObj A ⊕ bangObj A}
    (h : conCode x = conCode y) : x = y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hn : x.1 = y.1 := by have := congrArg Prod.fst h; dsimp [conCode] at this; omega
      have ha := congrArg (fun p : bangObj A => p.2) h
      exact congrArg Sum.inl (Prod.ext hn ha)
    | inr y => have := congrArg Prod.fst h; dsimp [conCode] at this; omega
  | inr x =>
    cases y with
    | inl y => have := congrArg Prod.fst h; dsimp [conCode] at this; omega
    | inr y =>
      have hn : x.1 = y.1 := by have := congrArg Prod.fst h; dsimp [conCode] at this; omega
      have ha := congrArg (fun p : bangObj A => p.2) h
      exact congrArg Sum.inr (Prod.ext hn ha)

/-- The `T ⊗ T ◁ T` embedding uses even and odd copies. -/
def con (A : Type u) : Map (bangObj A ⊕ bangObj A) (bangObj A) :=
  ofInjection conCode conCode_injective

/-- The `K_I ◁ T` embedding is empty. -/
def weak (A : Type u) : Map Empty (bangObj A) := emptyEmbed _

theorem graph_dig : Monoidal.Graph (dig A) digCode := fun _ _ => Iff.rfl
theorem graph_der : Monoidal.Graph (der A) (fun a => (0, a)) := fun _ _ => Iff.rfl
theorem graph_con : Monoidal.Graph (con A) conCode := fun _ _ => Iff.rfl
theorem graph_weak : Monoidal.Graph (weak A) (fun e => Empty.elim e) := fun e => nomatch e

/-- All four embedding/projection equations. -/
theorem exponential_retracts (A : Type u) :
    comp (dig A) (dagger (dig A)) = id (bangObj (bangObj A)) ∧
    comp (der A) (dagger (der A)) = id A ∧
    comp (con A) (dagger (con A)) = id (bangObj A ⊕ bangObj A) ∧
    comp (weak A) (dagger (weak A)) = id Empty :=
  ⟨Monoidal.graph_retract graph_dig, Monoidal.graph_retract graph_der,
    Monoidal.graph_retract graph_con, Monoidal.graph_retract graph_weak⟩

/-- Naturality of digging, including partial domains. -/
theorem dig_natural (f : Map A B) :
    comp (bang (bang f)) (dig B) = comp (dig A) (bang f) := by
  apply ext
  intro x y
  rcases x with ⟨n, m, a⟩
  rcases y with ⟨k, b⟩
  constructor
  · rintro ⟨⟨n', m', b'⟩, ⟨hn, hm, hf⟩, he⟩
    have eq : (TreeCalculus.Gat.ginPair n' m', b') = (k, b) := he
    cases hn; cases hm; cases eq
    exact ⟨digCode (n, m, a), rfl, rfl, hf⟩
  · rintro ⟨p, hp, hn, hf⟩
    have eq : digCode (n, m, a) = p := hp
    subst p
    exact ⟨(n, m, b), ⟨rfl, rfl, hf⟩, Prod.ext hn rfl⟩

/-- Naturality of the fixed copy. -/
theorem der_natural (f : Map A B) :
    comp f (der B) = comp (der A) (bang f) := by
  apply ext
  intro a y
  rcases y with ⟨n, b⟩
  constructor
  · rintro ⟨b', hf, he⟩
    have eq : (0, b') = (n, b) := he
    cases eq
    exact ⟨(0, a), rfl, rfl, hf⟩
  · rintro ⟨p, hp, hn, hf⟩
    have eq : (0, a) = p := hp
    subst p
    exact ⟨b, hf, Prod.ext hn rfl⟩

/-- Naturality of the disjoint address split. -/
theorem con_natural (f : Map A B) :
    comp (sum (bang f) (bang f)) (con B) = comp (con A) (bang f) := by
  apply ext
  intro x y
  constructor
  · rintro ⟨p, hp, he⟩
    have eq : conCode p = y := he
    subst y
    cases x <;> cases p <;> try exact False.elim hp
    · exact ⟨conCode (.inl _), rfl, congrArg (fun n => 2 * n) hp.1, hp.2⟩
    · exact ⟨conCode (.inr _), rfl, congrArg (fun n => 2 * n + 1) hp.1, hp.2⟩
  · rintro ⟨p, hp, hn, hf⟩
    have eq : conCode x = p := hp
    subst p
    rcases y with ⟨n, b⟩
    rcases x with (⟨m, a⟩ | ⟨m, a⟩)
    · exact ⟨.inl (m, b), ⟨rfl, hf⟩, Prod.ext hn rfl⟩
    · exact ⟨.inr (m, b), ⟨rfl, hf⟩, Prod.ext hn rfl⟩

/-- Naturality of the empty-domain embedding. -/
theorem weak_natural (f : Map A B) :
    comp (id Empty) (weak B) = comp (weak A) (bang f) := by
  apply ext; intro e; cases e

/-- Dagger reverses a commuting square. -/
theorem reverse_square {s : Map A B} {t : Map C D}
    {h : Map B D} {k : Map A C}
    (hs : comp (dagger s) s = id B) (ht : comp t (dagger t) = id C)
    (eq : comp s h = comp k t) : comp (dagger k) s = comp t (dagger h) := by
  calc
    comp (dagger k) s = comp (comp t (dagger t)) (comp (dagger k) s) := by rw [ht, id_comp]
    _ = comp t (comp (comp (dagger t) (dagger k)) s) := by simp only [comp_assoc]
    _ = comp t (comp (comp (dagger h) (dagger s)) s) := by
      rw [← dagger_comp k t, ← eq, dagger_comp]
    _ = comp t (dagger h) := by rw [comp_assoc (dagger h), hs, comp_id]

/-- The tensor comparison of the composite functor `TT`. -/
def doubleTensor (A : Type u) (B : Type v) :=
  comp (tensorator (bangObj A) (bangObj B)) (bang (tensorator A B))

/-- Interleave the two pairs of tags for the pointwise tensor functor `T ⊗ T`. -/
def middleFour {X : Type u} {Y : Type v} :
    ((X ⊕ X) ⊕ (Y ⊕ Y)) → ((X ⊕ Y) ⊕ (X ⊕ Y))
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr x) => .inr (.inl x)
  | .inr (.inl y) => .inl (.inr y)
  | .inr (.inr y) => .inr (.inr y)

/-- Middle-four exchange is a total symmetry of four sum positions. -/
def fourExchange (X : Type u) (Y : Type v) :
    Map ((X ⊕ X) ⊕ (Y ⊕ Y)) ((X ⊕ Y) ⊕ (X ⊕ Y)) :=
  ofBijection middleFour
    (fun x => match x with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr b) => .inr (.inl b)
      | .inr (.inl a) => .inl (.inr a)
      | .inr (.inr b) => .inr (.inr b))
    (by intro x; rcases x with ((a | a) | (b | b)) <;> rfl)
    (by intro x; rcases x with ((a | b) | (a | b)) <;> rfl)

/-- Tensor comparison of the pointwise tensor functor `T ⊗ T`. -/
def splitTensor (A : Type u) (B : Type v) :=
  comp (fourExchange (bangObj A) (bangObj B)) (sum (tensorator A B) (tensorator A B))

/-- Digging is compatible with the composite tensor comparison. -/
theorem dig_monoidal (A : Type u) (B : Type v) :
    comp (doubleTensor A B) (dig (A ⊕ B)) =
      comp (sum (dig A) (dig B)) (tensorator A B) := by
  refine Monoidal.graph_ext
    (Monoidal.graph_comp (Monoidal.graph_comp graph_tensorator (graph_bang graph_tensorator)) graph_dig)
    (Monoidal.graph_comp (Monoidal.graph_sum graph_dig graph_dig) graph_tensorator) ?_
  intro x
  rcases x with (⟨n, m, a⟩ | ⟨n, m, b⟩) <;> rfl

/-- The selected copy respects the tensor comparison. -/
theorem der_monoidal (A : Type u) (B : Type v) :
    der (A ⊕ B) = comp (sum (der A) (der B)) (tensorator A B) := by
  refine Monoidal.graph_ext graph_der
    (Monoidal.graph_comp (Monoidal.graph_sum graph_der graph_der) graph_tensorator) ?_
  intro x
  cases x <;> rfl

/-- Contraction respects middle-four exchange and sum distribution. -/
theorem con_monoidal (A : Type u) (B : Type v) :
    comp (splitTensor A B) (con (A ⊕ B)) =
      comp (sum (con A) (con B)) (tensorator A B) := by
  refine Monoidal.graph_ext
    (Monoidal.graph_comp (Monoidal.graph_comp (fun _ _ => Iff.rfl)
      (Monoidal.graph_sum graph_tensorator graph_tensorator)) graph_con)
    (Monoidal.graph_comp (Monoidal.graph_sum graph_con graph_con) graph_tensorator) ?_
  intro x
  rcases x with ((⟨n, a⟩ | ⟨n, a⟩) | (⟨n, b⟩ | ⟨n, b⟩)) <;> rfl

/-- Weakening respects the tensor comparison of the constant-unit functor. -/
theorem weak_monoidal (A : Type u) (B : Type v) :
    comp (sumUnit Empty) (weak (A ⊕ B)) =
      comp (sum (weak A) (weak B)) (tensorator A B) := by
  apply ext
  intro x
  cases x with
  | inl e => cases e
  | inr e => cases e

end TreeCalculus.Pinj.Lca
