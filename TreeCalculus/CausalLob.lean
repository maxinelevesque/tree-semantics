/-
# Schedules, pullback, causal depth and span

`Schedule` is a strictly increasing map from causal time to natural-number
stages. `Schedule.pullPred` and `Schedule.pullPresheaf` are reindexing along
it. **`Schedule.pull_later`** and `Schedule.pullLater` compare pullback of
later with later of pullback; only strict monotonicity is required.
`Schedule.pull_gfix` transports the step-indexed fixed point equation.

`FinitePast` enumerates exactly the strict predecessors of each event.
**`depth_schedule`** proves that recursive predecessor height is a schedule,
and **`depth_least`** proves it is the least one. For an exhaustive finite
event list, **`span_le_rounds`** and **`depth_fits_span`** characterize span
as the least round bound of a schedule. **`span_eq_succ_max`** states the
one-plus-maximum-depth formula for nonempty lists; the empty list has span zero.

Not proved here. No net run or series-parallel schedule is instantiated, and
no processor-capacity or greedy-scheduling theorem is transferred from `SP`.
Pullback is not asserted to commute isomorphically with later.
-/
import TreeCalculus.CausalCore

namespace TreeCalculus.Causal

universe u v

variable {E : Type u} {T : Time E}

/-- A layering without a capacity bound: strict causality increases the round. -/
structure Schedule (T : Time E) where
  stage : E → Nat
  strict : ∀ {d e}, T.lt d e → stage d < stage e

namespace Schedule

theorem mono (s : Schedule T) {d e : E} (h : T.le d e) : s.stage d ≤ s.stage e := by
  rcases h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (s.strict h)

theorem le_map (s : Schedule T) {d e : E} (h : T.le d e) :
    natTime.le (s.stage d) (s.stage e) := by
  rcases Nat.eq_or_lt_of_le (s.mono h) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Pull an ordinary step-indexed predicate back along a schedule. -/
def pullPred (s : Schedule T) {α : Type v} (P : Pred natTime α) : Pred T α where
  holds e a := P.holds (s.stage e) a
  down h p := P.down (s.le_map h) p

/-- Pullback of later entails later of pullback. -/
theorem pull_later (s : Schedule T) {α : Type v} (P : Pred natTime α) :
    Valid ((s.pullPred P.later).imp (s.pullPred P).later) :=
  fun _ _ _ _ p d hd => p (s.stage d) (s.strict hd)

theorem pull_valid (s : Schedule T) {α : Type v} {P : Pred natTime α}
    (h : Valid P) : Valid (s.pullPred P) := fun e a => h (s.stage e) a

/-- A step-indexed guarded definition still satisfies its equation after reindexing. -/
theorem pull_gfix (s : Schedule T) {α : Type}
    {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Tree.Contractive F) :
    ∀ e a, Tree.gfix F (s.stage e) a ↔ F (Tree.gfix F) (s.stage e) a :=
  fun e a => Tree.gfix_eq hF (s.stage e) a

/-- Presheaf pullback is precomposition on objects and restrictions. -/
def pullPresheaf (s : Schedule T) (X : Presheaf.{0,v} natTime) : Presheaf.{u,v} T where
  Obj e := X.Obj (s.stage e)
  res h := X.res (s.le_map h)
  res_id e x := X.res_id (s.stage e) x
  res_comp h k x := X.res_comp (s.le_map h) (s.le_map k) x

/-- The presheaf comparison evaluates a stage family at scheduled predecessors. -/
def pullLater (s : Schedule T) (X : Presheaf.{0,v} natTime) :
    Presheaf.Hom (s.pullPresheaf X.later) (s.pullPresheaf X).later where
  app _ x :=
    { val d hd := x.val (s.stage d) (s.strict hd)
      compatible hd h := x.compatible (s.strict hd) (s.le_map h) }
  natural _ _ := Presheaf.Matching.ext fun _ _ => rfl

/-- The schedule comparison preserves the next map. -/
theorem pullLater_next (s : Schedule T) (X : Presheaf.{0,v} natTime)
    (e : E) (x : X.Obj (s.stage e)) :
    (s.pullLater X).app e ((Presheaf.next X).app (s.stage e) x) =
      (Presheaf.next (s.pullPresheaf X)).app e x :=
  Presheaf.Matching.ext fun _ _ => rfl

/-- Incomparable events may share a round; comparable events cannot. -/
theorem equal_round_incomparable (s : Schedule T) {d e : E}
    (h : s.stage d = s.stage e) : ¬ T.lt d e ∧ ¬ T.lt e d := by
  constructor
  · intro hd
    have := s.strict hd
    omega
  · intro hd
    have := s.strict hd
    omega

end Schedule

/-- Exact finite predecessor enumeration; duplicates are harmless. -/
structure FinitePast (T : Time E) where
  preds : E → List E
  mem_iff : ∀ d e, d ∈ preds e ↔ T.lt d e

/-- The maximum of a finite list of natural-number weights, with empty maximum zero. -/
def maxWeight {β : Type v} (f : β → Nat) : List β → Nat
  | [] => 0
  | x :: xs => max (f x) (maxWeight f xs)

theorem weight_le_max {β : Type v} (f : β → Nat) {xs : List β} {x : β}
    (h : x ∈ xs) : f x ≤ maxWeight f xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxWeight_le {β : Type v} (f : β → Nat) (xs : List β) (n : Nat)
    (h : ∀ x, x ∈ xs → f x ≤ n) : maxWeight f xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

/-- Zero at minimal events, one plus the maximum predecessor depth otherwise. -/
noncomputable def depth (p : FinitePast T) : E → Nat :=
  T.wf.fix fun e ih => maxWeight
    (fun d : {d // d ∈ p.preds e} => ih d.val ((p.mem_iff d.val e).mp d.property) + 1)
    (p.preds e).attach

theorem depth_eq (p : FinitePast T) (e : E) : depth p e =
    maxWeight (fun d : {d // d ∈ p.preds e} => depth p d.val + 1) (p.preds e).attach := by
  unfold depth
  rw [WellFounded.fix_eq]

/-- Predecessor depth strictly increases along causality. -/
theorem depth_strict (p : FinitePast T) {d e : E} (h : T.lt d e) : depth p d < depth p e := by
  rw [depth_eq p e]
  have hm := (p.mem_iff d e).mpr h
  have := weight_le_max
    (fun c : {c // c ∈ p.preds e} => depth p c.val + 1)
    ((p.preds e).mem_attach ⟨d, hm⟩)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this

noncomputable def depth_schedule (p : FinitePast T) : Schedule T := ⟨depth p, depth_strict p⟩

/-- Depth is pointwise below every strictly increasing natural-number schedule. -/
theorem depth_least (p : FinitePast T) (s : Schedule T) : ∀ e, depth p e ≤ s.stage e := by
  intro e
  induction e using T.wf.induction with
  | h e ih =>
    rw [depth_eq]
    apply maxWeight_le
    intro d _
    have hd := (p.mem_iff d.val e).mp d.property
    have := ih d.val hd
    have := s.strict hd
    omega

/-- Number of rounds used by the canonical depth layering on an event list. -/
noncomputable def span (p : FinitePast T) (events : List E) : Nat :=
  maxWeight (fun e => depth p e + 1) events

theorem span_nil (p : FinitePast T) : span p [] = 0 := rfl

theorem depth_fits_span (p : FinitePast T) (events : List E)
    (complete : ∀ e, e ∈ events) : ∀ e, depth p e < span p events := by
  intro e
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (weight_le_max (fun d => depth p d + 1) (complete e))

/-- Any schedule fitting in `rounds` rounds has at least the canonical span. -/
theorem span_le_rounds (p : FinitePast T) (events : List E) (s : Schedule T)
    (rounds : Nat) (fits : ∀ e, e ∈ events → s.stage e < rounds) : span p events ≤ rounds := by
  apply maxWeight_le
  intro e he
  have := depth_least p s e
  have := fits e he
  omega

theorem maxWeight_succ {β : Type v} (f : β → Nat) (xs : List β) (hne : xs ≠ []) :
    maxWeight (fun x => f x + 1) xs = maxWeight f xs + 1 := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => simp [maxWeight]
    | cons y ys =>
      change max (f x + 1) (maxWeight (fun x => f x + 1) (y :: ys)) =
        max (f x) (maxWeight f (y :: ys)) + 1
      rw [ih (by intro h; cases h)]
      omega

/-- The nonempty finite-run formula; the explicit exception is the empty run. -/
theorem span_eq_succ_max (p : FinitePast T) (events : List E) (hne : events ≠ []) :
    span p events = maxWeight (depth p) events + 1 :=
  maxWeight_succ (depth p) events hne

end TreeCalculus.Causal
