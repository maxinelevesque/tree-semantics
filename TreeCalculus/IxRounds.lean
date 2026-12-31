/-
# A total synchronous round on finite interaction nets

**`round`** is a function on nets that executes every initially enabled
interaction once. On well-formed nets of checked deterministic tables,
**`round_eq_target`** identifies it with the target of any `Event.MaximalRound`,
so the result is independent of enumeration. Finiteness is obtained from
`WF.finite`, without assuming that the source terminates. Normal nets are fixed.

**`normalize`** states that iterating this function for exactly the intrinsic
span reaches the reference normal form, with total interaction work equal to
intrinsic work. **`agrees_async`** compares that result and work with every
asynchronous finishing run. Equality retains names and scalar loops.

Not proved here. The function uses classical choice of a finite enumeration
and its executable batch; no computable enumeration of function stores is
provided. Malformed nets are fixed by convention. Hardware transport costs,
processor bounds, and invariance under renaming nonsymmetric self-rules are
not addressed.
-/
import TreeCalculus.IxEventRounds

namespace TreeCalculus.Ix.Rounds

variable {S : Signature} {T : Table S} {N M F : Net S}

/-- A possibly empty execution of exactly the initially enabled labels. -/
structure Batch (T : Table S) (N : Net S) where
  events : List Event.Label
  target : Net S
  run : Event.Run T N events target
  initial : ∀ e, e ∈ events ↔ ∃ M, Event.LStep T N e M

/-- Remove duplicate labels using decidable equality of canonical names. -/
def distinctLabels : List Event.Label → List Event.Label
  | [] => []
  | e :: es => if e ∈ distinctLabels es then distinctLabels es else e :: distinctLabels es

theorem mem_distinctLabels (e : Event.Label) (xs : List Event.Label) :
    e ∈ distinctLabels xs ↔ e ∈ xs := by
  induction xs generalizing e with
  | nil => simp [distinctLabels]
  | cons a as ih =>
    by_cases ha : a ∈ distinctLabels as
    · rw [distinctLabels, ite_eq_left ha, ih e, List.mem_cons]
      have ham := (ih a).mp ha
      constructor
      · exact Or.inr
      · rintro (rfl | he)
        · exact ham
        · exact he
    · simp only [distinctLabels, ite_eq_right ha, List.mem_cons, ih e]

theorem distinctLabels_nodup (xs : List Event.Label) : (distinctLabels xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    simp only [distinctLabels]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

/-- Every WF net has finitely many enabled labels, whether or not it finishes. -/
theorem enabled_finite (T : Table S) (hw : WF N) :
    ∃ xs : List Event.Label, xs.Nodup ∧
      ∀ e, e ∈ xs ↔ ∃ M, Event.LStep T N e M := by
  classical
  obtain ⟨names, hnames⟩ := hw.finite
  let pairs := names.flatMap (fun a => names.map (fun b => (a, b)))
  let xs := distinctLabels (pairs.filter (fun e => ∃ M, Event.LStep T N e M))
  refine ⟨xs, distinctLabels_nodup _, ?_⟩
  intro e
  simp only [xs, mem_distinctLabels, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨M, hs⟩
    have hp : e ∈ pairs := by
      cases hs with
      | @fire r a b _ he =>
        exact List.mem_flatMap.mpr ⟨a, (hnames a).mp he.active.left,
          List.mem_map.mpr ⟨b, (hnames b).mp he.active.right, rfl⟩⟩
    exact ⟨hp, ⟨M, hs⟩⟩

/-- An executable full batch exists without a normalization premise. -/
theorem batch_exists (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) :
    Nonempty (Batch T N) := by
  obtain ⟨xs, hnd, hen⟩ := enabled_finite T hw
  obtain ⟨M, hr⟩ := Event.run_of_coenabled ht hd hw xs hnd
    (fun e he => (hen e).mp he)
  exact ⟨⟨xs, M, hr, hen⟩⟩

/-- Choose an executable batch from the finite enabled-label enumeration. -/
noncomputable def batch (ht : WellFormed T) (hd : Deterministic T)
    (N : Net S) (hw : WF N) : Batch T N :=
  Classical.choice (batch_exists ht hd hw)

/-- One synchronous maximal-parallel round; malformed inputs are fixed. -/
noncomputable def round (T : Table S) (ht : WellFormed T) (hd : Deterministic T)
    (N : Net S) : Net S := by
  classical
  exact if hw : WF N then (batch ht hd N hw).target else N

/-- Interaction count of one round; zero on malformed inputs. -/
noncomputable def roundWork (T : Table S) (ht : WellFormed T)
    (hd : Deterministic T) (N : Net S) : Nat := by
  classical
  exact if hw : WF N then (batch ht hd N hw).events.length else 0

theorem round_eq_batch (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) :
    round T ht hd N = (batch ht hd N hw).target := by
  classical
  simp only [round, dite_eq_left hw]

theorem roundWork_eq_batch (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) :
    roundWork T ht hd N = (batch ht hd N hw).events.length := by
  classical
  simp only [roundWork, dite_eq_left hw]

/-- Any full batch has the chosen round's target and interaction count. -/
theorem batch_agrees (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (b : Batch T N) : round T ht hd N = b.target ∧
      roundWork T ht hd N = b.events.length := by
  let a := batch ht hd N hw
  have hp : a.events.Perm b.events :=
    (List.perm_ext_iff_of_nodup (a.run.nodup ht hw) (b.run.nodup ht hw)).mpr
      (fun e => (a.initial e).trans (b.initial e).symm)
  exact ⟨(round_eq_batch ht hd hw).trans (a.run.perm_target ht hd hw b.run hp),
    (roundWork_eq_batch ht hd hw).trans hp.length_eq⟩

/-- Enumeration-independent agreement with the committed maximal-round relation. -/
theorem round_eq_target (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    {xs : List Event.Label} (r : Event.MaximalRound T N xs M) :
    round T ht hd N = M ∧ roundWork T ht hd N = xs.length :=
  batch_agrees ht hd hw ⟨xs, M, r.run, r.initial⟩

/-- A WF round is an actual net run of precisely its recorded work. -/
theorem round_steps (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) :
    Steps T N (roundWork T ht hd N) (round T ht hd N) := by
  rw [round_eq_batch ht hd hw, roundWork_eq_batch ht hd hw]
  exact (batch ht hd N hw).run.steps

theorem round_wf (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) :
    WF (round T ht hd N) := (round_steps ht hd hw).wf ht hw

/-- Normal nets are fixed, with no interaction work. -/
theorem round_normal (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (hn : Normal T N) :
    round T ht hd N = N ∧ roundWork T ht hd N = 0 := by
  have h := (round_steps ht hd hw).of_normal hn
  exact ⟨h.2, h.1⟩

/-- A nonnormal WF input executes a nonempty maximal round. -/
theorem round_maximal (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (hn : ¬ Normal T N) :
    ∃ xs, Event.MaximalRound T N xs (round T ht hd N) := by
  let b := batch ht hd N hw
  have hne : b.events ≠ [] := by
    intro he
    apply hn
    intro M hs
    obtain ⟨e, hl⟩ := Event.label_step hs
    have hm := (b.initial e).mpr ⟨M, hl⟩
    simp [he] at hm
  rw [round_eq_batch ht hd hw]
  exact ⟨b.events, b.run, hne, b.initial⟩

/-- Iterate ideal rounds, applying the first round before recursing. -/
noncomputable def iterate (T : Table S) (ht : WellFormed T) (hd : Deterministic T) :
    Nat → Net S → Net S
  | 0, N => N
  | n + 1, N => iterate T ht hd n (round T ht hd N)

/-- Total interaction work of a fixed number of ideal rounds. -/
noncomputable def totalWork (T : Table S) (ht : WellFormed T)
    (hd : Deterministic T) : Nat → Net S → Nat
  | 0, _ => 0
  | n + 1, N => roundWork T ht hd N + totalWork T ht hd n (round T ht hd N)

/-- Function iteration realizes any relational maximal-round execution. -/
theorem iterate_rounds (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (r : Event.MaximalRounds T N F) :
    iterate T ht hd r.count N = F ∧ totalWork T ht hd r.count N = r.events.length := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons xs first rest ih =>
    obtain ⟨he, hc⟩ := round_eq_target ht hd hw first
    have hh := ih (first.run.wf ht hw)
    constructor
    · simpa only [Event.MaximalRounds.count, iterate, he] using hh.1
    · simp only [Event.MaximalRounds.count, totalWork, Event.MaximalRounds.events,
        List.length_append, he, hc, hh.2]

/-- Exactly span rounds reach the normal form and perform exactly intrinsic work. -/
theorem normalize (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (c : Event.Finishing T N) :
    iterate T ht hd (c.span ht hd hw) N = c.target ∧
      totalWork T ht hd (c.span ht hd hw) N = c.work ht hd hw := by
  obtain ⟨r, hr⟩ := Event.maximalRounds_span c ht hd hw
  have hh := iterate_rounds ht hd hw r
  rw [hr] at hh
  have hl := (Steps.unique ht hd hw c.run.steps c.normal r.run.steps c.normal).1
  exact ⟨hh.1, hh.2.trans (hl.trans (c.work_eq_length ht hd hw).symm)⟩

/-- No prefix shorter than a nonempty-round execution has a normal target. -/
theorem rounds_not_early (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (r : Event.MaximalRounds T N F) (k : Nat) (hk : k < r.count) :
    ¬ Normal T (iterate T ht hd k N) := by
  induction r generalizing k with
  | nil => simp [Event.MaximalRounds.count] at hk
  | cons xs first rest ih =>
    cases k with
    | zero =>
      intro hn
      have hz := (first.run.steps.of_normal hn).1
      exact first.nonempty (List.length_eq_zero_iff.mp hz)
    | succ k =>
      have hlt : k < rest.count := by
        simp only [Event.MaximalRounds.count] at hk
        omega
      have hh := ih (first.run.wf ht hw) k hlt
      simpa only [iterate, (round_eq_target ht hd hw first).1] using hh

/-- Span is the first normal round, not just an upper bound on normalization. -/
theorem before_span_not_normal (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (c : Event.Finishing T N) (k : Nat) (hk : k < c.span ht hd hw) :
    ¬ Normal T (iterate T ht hd k N) := by
  obtain ⟨r, hr⟩ := Event.maximalRounds_span c ht hd hw
  exact rounds_not_early ht hd hw r k (by simpa only [hr] using hk)

/-- Synchronous normalization agrees in result and work with every finishing run. -/
theorem agrees_async (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (c : Event.Finishing T N) {n : Nat} (hr : Steps T N n F) (hn : Normal T F) :
    iterate T ht hd (c.span ht hd hw) N = F ∧
      totalWork T ht hd (c.span ht hd hw) N = n := by
  have hs := normalize ht hd hw c
  have ha := Steps.unique ht hd hw c.run.steps c.normal hr hn
  exact ⟨hs.1.trans ha.2.symm,
    hs.2.trans ((c.work_eq_length ht hd hw).trans ha.1.symm)⟩

end TreeCalculus.Ix.Rounds
