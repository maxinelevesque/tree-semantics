/-
# Guarded predicates and presheaves on well-founded causal time

`Time` records a transitive, irreflexive, well-founded strict order. `Pred`
is a downward closed predicate, with Kripke implication and `Pred.later`
quantifying over all strict predecessors. **`valid_lob`** proves the internal
Löb axiom; K, 4, necessitation and non-reflexivity are also proved.
**`gfix_eq`** and **`gfix_unique`** give the unique fixed point of any
contractive predicate transformer. `natTime`, `ofSType`, and `gfix_nat`
compare these constructions with `Tree.Guard` exactly.

`Presheaf` records families with restriction maps. Its later object consists
of compatible predecessor families, and `Presheaf.next` is restriction.
**`Presheaf.lob`** says every morphism from later to the original presheaf
has exactly one compatible fixed section. The construction uses well-founded
induction, including a proof that the recursive values are compatible.

Not proved here. No interaction-net run supplies the causal order yet; no
realizability tripos over this order or recursive domain equations are built.
On ℕ, agreement with `Guard` is proved for predicates and their fixed points
(`ofSType_later`, `ofSType_valid`, `gfix_nat`), but the presheaf later is not
shown to reduce to the shift `(▸X) 0 ≅ Unit`, `(▸X) (n+1) ≅ X n`.
The comparison with Mathlib categories is in the separate bridge.
-/
import TreeCalculus.Guard

namespace TreeCalculus.Causal

universe u v w

/-- Strict causal time; the non-strict order is its reflexive closure. -/
structure Time (E : Type u) where
  lt : E → E → Prop
  irrefl : ∀ e, ¬ lt e e
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  wf : WellFounded lt

variable {E : Type u} (T : Time E)

def Time.le (a b : E) : Prop := a = b ∨ T.lt a b

theorem Time.le_refl (e : E) : T.le e e := Or.inl rfl

theorem Time.le_trans {a b c : E} (h : T.le a b) (k : T.le b c) : T.le a c := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  · exact Or.inr (T.trans h k)

theorem Time.lt_of_lt_le {a b c : E} (h : T.lt a b) (k : T.le b c) : T.lt a c := by
  rcases k with rfl | k
  · exact h
  · exact T.trans h k

theorem Time.lt_of_le_lt {a b c : E} (h : T.le a b) (k : T.lt b c) : T.lt a c := by
  rcases h with rfl | h
  · exact k
  · exact T.trans h k

/-- A downward closed indexed predicate, with arbitrary realizers `α`. -/
structure Pred (α : Type v) where
  holds : E → α → Prop
  down : ∀ {d e a}, T.le d e → holds e a → holds d a

variable {T} {α : Type v}

def Pred.bot : Pred T α := ⟨fun _ _ => False, fun _ h => h⟩

/-- Kripke implication includes the current stage. -/
def Pred.imp (P Q : Pred T α) : Pred T α where
  holds e a := ∀ d, T.le d e → P.holds d a → Q.holds d a
  down h pq d hd := pq d (T.le_trans hd h)

/-- Later means truth at every strict predecessor, including all branches. -/
def Pred.later (P : Pred T α) : Pred T α where
  holds e a := ∀ d, T.lt d e → P.holds d a
  down h p d hd := p d (T.lt_of_lt_le hd h)

def Valid (P : Pred T α) : Prop := ∀ e a, P.holds e a

theorem valid_K (P Q : Pred T α) :
    Valid ((P.imp Q).later.imp (P.later.imp Q.later)) := by
  intro e a d _ pq k hk p j hj
  exact pq j (T.lt_of_lt_le hj hk) j (T.le_refl j) (p j hj)

theorem valid_next (P : Pred T α) : Valid (P.imp P.later) :=
  fun _ _ _ _ p _d hd => P.down (Or.inr hd) p

theorem valid_4 (P : Pred T α) : Valid (P.later.imp P.later.later) :=
  fun _ _ _ _ p _d hd k hk => p k (T.trans hk hd)

theorem valid_nec {P : Pred T α} (h : Valid P) : Valid P.later :=
  fun _ a d _ => h d a

/-- The internal Löb axiom on any well-founded causal order. -/
theorem valid_lob (P : Pred T α) : Valid ((P.later.imp P).imp P) := by
  intro e a d _ h
  have go : ∀ k, T.le k d → P.holds k a := by
    intro k
    induction k using T.wf.induction with
    | h k ih =>
      intro hk
      exact h k hk (fun j hj => ih j hj (T.le_trans (Or.inr hj) hk))
  exact go d (T.le_refl d)

/-- Later is not reflexive on a nonempty event type and nonempty realizer type. -/
theorem not_valid_refl [Nonempty E] [Nonempty α] :
    ¬ Valid ((Pred.bot (T := T) (α := α)).later.imp Pred.bot) := by
  intro h
  have empty : Valid (Pred.bot (T := T) (α := α)) := by
    intro e a
    exact valid_lob Pred.bot e a e (T.le_refl e) (fun d _ => h d a d (T.le_refl d))
  exact empty (Classical.choice ‹Nonempty E›) (Classical.choice ‹Nonempty α›)

/-- A transformer depends only on its argument at strict predecessors. -/
def Contractive (T : Time E) (F : (E → α → Prop) → E → α → Prop) : Prop :=
  ∀ X Y e, (∀ d, T.lt d e → ∀ a, X d a ↔ Y d a) → ∀ a, F X e a ↔ F Y e a

/-- Well-founded recursion extends unused future stages by false. -/
noncomputable def gfix (T : Time E) (F : (E → α → Prop) → E → α → Prop) : E → α → Prop := by
  classical
  exact T.wf.fix fun e ih => F (fun d a => if h : T.lt d e then ih d h a else False) e

/-- The recursively constructed predicate unfolds to the transformer. -/
theorem gfix_eq {F : (E → α → Prop) → E → α → Prop} (hF : Contractive T F) :
    ∀ e a, gfix T F e a ↔ F (gfix T F) e a := by
  classical
  intro e a
  conv => lhs; unfold gfix; rw [WellFounded.fix_eq]
  exact hF _ _ e (fun d hd b => by simp only [dite_eq_left hd]; rfl) a

/-- Any two fixed points of a contractive transformer agree everywhere. -/
theorem gfix_unique {F : (E → α → Prop) → E → α → Prop} (hF : Contractive T F)
    {P Q : E → α → Prop} (hP : ∀ e a, P e a ↔ F P e a)
    (hQ : ∀ e a, Q e a ↔ F Q e a) : ∀ e a, P e a ↔ Q e a := by
  intro e
  induction e using T.wf.induction with
  | h e ih => exact fun a => (hP e a).trans ((hF P Q e ih a).trans (hQ e a).symm)

/-- Ordinary step indices as causal time. -/
def natTime : Time Nat := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans, Nat.lt_wfRel.wf⟩

/-- Translation of the existing tree-valued step-indexed types. -/
def ofSType (P : Tree.SType) : Pred natTime Tree where
  holds := P.P
  down h p := P.mono_le (by rcases h with h | h; exact Nat.le_of_eq h; exact Nat.le_of_lt h) p

theorem ofSType_later (P : Tree.SType) (n : Nat) (a : Tree) :
    (ofSType P).later.holds n a ↔ (ofSType P.later).holds n a := Iff.rfl

theorem ofSType_valid (P : Tree.SType) : Valid (ofSType P) ↔ Tree.Valid P := Iff.rfl

theorem ofSType_imp (P Q : Tree.SType) (n : Nat) (a : Tree) :
    ((ofSType P).imp (ofSType Q)).holds n a ↔ (ofSType (P.imp Q)).holds n a := by
  constructor
  · intro h m hm
    exact h m (by cases Nat.eq_or_lt_of_le hm with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr h)
  · intro h m hm
    exact h m (by rcases hm with h | h; exact Nat.le_of_eq h; exact Nat.le_of_lt h)

/-- The causal recursive construction agrees with `Guard`'s finite iterates. -/
theorem gfix_nat {α : Type} {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Tree.Contractive F) :
    ∀ n a, gfix natTime F n a ↔ Tree.gfix F n a :=
  gfix_unique (T := natTime) (F := F) hF (gfix_eq (T := natTime) hF) (Tree.gfix_eq hF)

/-- A core presheaf, with restrictions along the reflexive causal order. -/
structure Presheaf (T : Time E) where
  Obj : E → Type v
  res : ∀ {d e}, T.le d e → Obj e → Obj d
  res_id : ∀ e (x : Obj e), res (T.le_refl e) x = x
  res_comp : ∀ {c d e} (h : T.le c d) (k : T.le d e) (x : Obj e),
    res h (res k x) = res (T.le_trans h k) x

namespace Presheaf

variable {X Y Z : Presheaf.{u,v} T}

/-- A morphism commutes with all restrictions. -/
structure Hom (X : Presheaf.{u,v} T) (Y : Presheaf.{u,w} T) where
  app : ∀ e, X.Obj e → Y.Obj e
  natural : ∀ {d e} (h : T.le d e) (x : X.Obj e),
    Y.res h (app e x) = app d (X.res h x)

def Hom.id (X : Presheaf.{u,v} T) : Hom X X := ⟨fun _ x => x, fun _ _ => rfl⟩

def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  app e x := g.app e (f.app e x)
  natural h x := by rw [g.natural, f.natural]

/-- The limit over the strict predecessor diagram. -/
structure Matching (X : Presheaf.{u,v} T) (e : E) where
  val : ∀ d, T.lt d e → X.Obj d
  compatible : ∀ {c d} (hd : T.lt d e) (h : T.le c d),
    X.res h (val d hd) = val c (T.lt_of_le_lt h hd)

theorem Matching.ext {e : E} {x y : Matching X e}
    (h : ∀ d hd, x.val d hd = y.val d hd) : x = y := by
  cases x with | mk x hx =>
    cases y with | mk y hy =>
      have : x = y := funext fun d => funext fun hd => h d hd
      cases this
      rfl

def Matching.restrict {d e : E} (h : T.le d e) (x : Matching X e) : Matching X d where
  val c hc := x.val c (T.lt_of_lt_le hc h)
  compatible hd k := x.compatible (T.lt_of_lt_le hd h) k

/-- Later on presheaves is the compatible-family construction. -/
def later (X : Presheaf.{u,v} T) : Presheaf.{u,max u v} T where
  Obj := Matching X
  res := Matching.restrict
  res_id _ _ := Matching.ext fun _ _ => rfl
  res_comp _ _ _ := Matching.ext fun _ _ => rfl

def laterMap (f : Hom X Y) : Hom X.later Y.later where
  app _ x := ⟨fun d hd => f.app d (x.val d hd), fun hd h => by
    rw [f.natural, x.compatible hd h]⟩
  natural _ _ := Matching.ext fun _ _ => rfl

/-- The next map sends a value to all its predecessor restrictions. -/
def next (X : Presheaf.{u,v} T) : Hom X X.later where
  app _ x := ⟨fun _ h => X.res (Or.inr h) x, fun _ _ => X.res_comp _ _ x⟩
  natural _ _ := Matching.ext fun _ _ => (X.res_comp _ _ _).symm

/-- A global compatible family of elements. -/
structure Section (X : Presheaf.{u,v} T) where
  val : ∀ e, X.Obj e
  compatible : ∀ {d e} (h : T.le d e), X.res h (val e) = val d

def Section.matching (x : Section X) (e : E) : Matching X e :=
  ⟨fun d _ => x.val d, fun _ h => x.compatible h⟩

/-- A section's predecessor values are exactly the image of its current value under next. -/
theorem Section.next_eq_matching (x : Section X) (e : E) :
    (next X).app e (x.val e) = x.matching e :=
  Matching.ext fun _ hd => x.compatible (Or.inr hd)

/-- The section-level fixed point equation for `f : later X → X`. -/
def Fixed (f : Hom X.later X) (x : Section X) : Prop :=
  ∀ e, x.val e = f.app e (x.matching e)

/-- Recursively generated values; the constructor requires compatible predecessors. -/
inductive Built (f : Hom X.later X) : ∀ e, X.Obj e → Prop where
  | intro (e : E) (y : Matching X e) (hy : ∀ d hd, Built f d (y.val d hd)) :
      Built f e (f.app e y)

theorem built_res (f : Hom X.later X) {e : E} {x : X.Obj e}
    (hx : Built f e x) {d : E} (h : T.le d e) : Built f d (X.res h x) := by
  cases hx with
  | intro e y hy =>
    have hb := Built.intro d (Matching.restrict h y) (fun c hc => hy c _)
    exact (f.natural h y).symm ▸ hb

theorem built_unique (f : Hom X.later X) :
    ∀ e (x y : X.Obj e), Built f e x → Built f e y → x = y := by
  intro e
  induction e using T.wf.induction with
  | h e ih =>
    intro x y hx hy
    cases hx with
    | intro _ a ha =>
      cases hy with
      | intro _ b hb =>
        exact congrArg (f.app e) (Matching.ext fun d hd => ih d hd _ _ (ha d hd) (hb d hd))

theorem built_exists (f : Hom X.later X) : ∀ e, ∃ x, Built f e x := by
  classical
  intro e
  induction e using T.wf.induction with
  | h e ih =>
    let y : Matching X e :=
      { val := fun d hd => Classical.choose (ih d hd)
        compatible := fun {c d} hd h => built_unique f c _ _
          (built_res f (Classical.choose_spec (ih d hd)) h)
          (Classical.choose_spec (ih c (T.lt_of_le_lt h hd))) }
    exact ⟨f.app e y, Built.intro e y (fun d hd => Classical.choose_spec (ih d hd))⟩

/-- A compatible fixed section, constructed without assuming inhabited fibres. -/
noncomputable def lobSection (f : Hom X.later X) : Section X where
  val e := Classical.choose (built_exists f e)
  compatible h := built_unique f _ _ _
    (built_res f (Classical.choose_spec (built_exists f _)) h)
    (Classical.choose_spec (built_exists f _))

theorem lobSection_fixed (f : Hom X.later X) : Fixed f (lobSection f) := by
  intro e
  exact built_unique f e _ _ (Classical.choose_spec (built_exists f e))
    (Built.intro e _ (fun d _ => Classical.choose_spec (built_exists f d)))

theorem fixed_unique (f : Hom X.later X) {x y : Section X}
    (hx : Fixed f x) (hy : Fixed f y) : x = y := by
  have h : ∀ e, x.val e = y.val e := by
    intro e
    induction e using T.wf.induction with
    | h e ih =>
      rw [hx e, hy e]
      exact congrArg (f.app e) (Matching.ext fun d hd => ih d hd)
  cases x with | mk x hx =>
    cases y with | mk y hy =>
      have : x = y := funext h
      cases this
      rfl

/-- Presheaf Löb: every later algebra has exactly one global fixed section. -/
theorem lob (f : Hom X.later X) :
    ∃ x : Section X, Fixed f x ∧ ∀ y : Section X, Fixed f y → y = x :=
  ⟨lobSection f, lobSection_fixed f, fun _ h => fixed_unique f h (lobSection_fixed f)⟩

end Presheaf
end TreeCalculus.Causal
