/-
# Labelled interaction-net steps and runs

`Label` is an oriented pair of canonical agent names. **`LStep.deterministic`**
proves uniqueness of the target for a fixed source and label in a deterministic
table. **`labelled_diamond`** preserves the two distinct labels and closes their
square with literally equal nets, including scalar loops. `Run` retains the
ordered event list and forgets to the W1 exact-length relation.

Not proved here. Event uniqueness and permutation invariance are in
`IxEventPerm`; the causal order and its finite schedules are in `IxEventOrder`.
No invariance under arbitrary renaming of a nonsymmetric self-rule is claimed.
-/
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ix.Event

/-- The oriented names of the two agents consumed by an interaction. -/
abbrev Label := Name × Name

/-- One step with its canonical event label exposed. -/
inductive LStep {S : Signature} (T : Table S) : Net S → Label → Net S → Prop where
  | fire {N : Net S} {r : Rule S} {a b : Name} :
      r ∈ T → Enabled N r a b → LStep T N (a, b) (Ix.fire N r a b)

/-- A finite run, recording events in execution order. -/
inductive Run {S : Signature} (T : Table S) : Net S → List Label → Net S → Prop where
  | nil (N) : Run T N [] N
  | cons {N M F e es} : LStep T N e M → Run T M es F → Run T N (e :: es) F

variable {S : Signature} {T : Table S} {N M F G : Net S}

/-- Forget a label without changing the underlying step. -/
theorem LStep.step {e : Label} (h : LStep T N e M) : Step T N M := by
  cases h with
  | fire hr he => exact he.step hr

/-- Every W1 step admits its actual oriented label. -/
theorem label_step (h : Step T N M) : ∃ e, LStep T N e M := by
  cases h with
  | fire hr ha hb hj ho => exact ⟨_, .fire hr ⟨ha, hb, hj, ho⟩⟩

theorem LStep.wf (ht : WellFormed T) (hw : WF N) {e : Label}
    (h : LStep T N e M) : WF M := h.step.wf ht hw

/-- The label and source determine the reduct. -/
theorem LStep.deterministic (hd : Deterministic T) {e : Label}
    (h : LStep T N e M) (g : LStep T N e G) : M = G := by
  cases h with
  | @fire r a b hr he =>
    cases g with
    | fire hs hf => exact same_pair_reduct hd hr hs he hf (.inl ⟨rfl, rfl⟩)

/-- Coincident unordered enabled pairs have the same oriented label. -/
theorem enabled_label_eq (hd : Deterministic T)
    {r s : Rule S} {a b c d : Name} (hr : r ∈ T) (hs : s ∈ T)
    (h : Enabled N r a b) (g : Enabled N s c d)
    (hp : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) : (a, b) = (c, d) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have hl : r.left = s.right := Option.some.inj (h.left.symm.trans g.right)
    have hh : r.right = s.left := Option.some.inj (h.right.symm.trans g.left)
    have hrs := deterministic_unique hd hr hs (.inr ⟨hl, hh⟩)
    subst s
    have hab := h.oriented.resolve_left (by simp [hl])
    have hba := g.oriented.resolve_left (by simp [hl])
    have hf := Name.before_asymm _ _ hab
    rw [hf] at hba
    cases hba

/-- Distinct enabled labels persist and commute, even across adjacent wires. -/
theorem labelled_diamond (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {e f : Label} (h : LStep T N e M) (g : LStep T N f G)
    (hne : e ≠ f) : ∃ C, LStep T M f C ∧ LStep T G e C := by
  cases h with
  | @fire r a b hr he =>
    cases g with
    | @fire s c d hs hf =>
      have hp : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
        fun hp => hne (enabled_label_eq hd hr hs he hf hp)
      have apart := he.active.disjoint hw.wiring hf.active hp
      obtain ⟨he', hf', eq⟩ := disjointCommutation T N r s a b c d
        hw hr hs (ht r hr) (ht s hs) he hf apart
      refine ⟨Ix.fire (Ix.fire N r a b) s c d, .fire hs he', ?_⟩
      rw [eq]
      exact .fire hr hf'

/-- Forget the event list, retaining its exact length. -/
theorem Run.steps {es : List Label} (h : Run T N es F) : Steps T N es.length F := by
  induction h with
  | nil => exact .refl _
  | cons hs _ ih => exact .step hs.step ih

/-- Label any W1 finite run. -/
theorem label_run {n : Nat} (h : Steps T N n F) :
    ∃ es, Run T N es F ∧ es.length = n := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl⟩
  | step hs _ ih =>
    obtain ⟨e, he⟩ := label_step hs
    obtain ⟨es, hr, hn⟩ := ih
    exact ⟨e :: es, .cons he hr, congrArg Nat.succ hn⟩

theorem Run.wf (ht : WellFormed T) (hw : WF N) {es : List Label}
    (h : Run T N es F) : WF F := h.steps.wf ht hw

/-- Concatenation retains the actual order of events. -/
theorem Run.append {es fs : List Label} (h : Run T N es M) (g : Run T M fs F) :
    Run T N (es ++ fs) F := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact .cons hs (ih g)

end TreeCalculus.Ix.Event
