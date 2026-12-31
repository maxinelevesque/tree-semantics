/-
# Labelled substrate micro-steps and fair normalization

**`Substrate`** specifies a projection from micro-states to nets: transport
(`none`) projects to equality, and a rewrite (`some e`) projects to the actual
labelled interaction `e`. **`Trace.project`** erases precisely the transport
labels, producing an actual net run with the same interaction labels.
**`Trace.finishing_agrees`** identifies its result and interaction count with
any reference finishing computation when its projection is normal.

**`Fair`** requires every interaction enabled at any time to be performed at
some later micro-step. **`fair_normalizes`** proves that a fair infinite
micro-trajectory starting above a finishing WF net reaches a normal projection.
**`fair_finishes`** also identifies the endpoint and work. The proof uses only
finite prefixes and the strict decrease of remaining interaction work.

The projection condition is an abstract hypothesis one would need to verify
for disp's lattice [disp], `docs/interaction-nets/disp-ic.md` section 4.
Fairness is an additional assumption, not a verified property of that lattice.

Not proved here. No concrete strands, grid, capacity, allocation, or chip
implementation is represented. Neither projection soundness nor fairness of
disp's actual lattice is established; its liveness is open in the cited note.
Backward thermodynamic rewrites are outside this forward-only interface.
Normal projection need not mean that the substrate stops transporting.
-/
import TreeCalculus.IxEventRounds

namespace TreeCalculus.Ix.Rounds

universe u

variable {S : Signature} {T : Table S}

/-- Abstract projection contract. Its application to disp is a hypothesis
[disp], `docs/interaction-nets/disp-ic.md` section 4, not an implementation fact. -/
structure Substrate (T : Table S) where
  State : Type u
  project : State → Net S
  micro : State → Option Event.Label → State → Prop
  sound : ∀ {x y e}, micro x e y →
    match e with
    | none => project x = project y
    | some label => Event.LStep T (project x) label (project y)

/-- Forgetting the micro-label gives identity or one abstract interaction. -/
theorem Substrate.projects_step (A : Substrate.{u} T) {x y : A.State}
    {e : Option Event.Label} (h : A.micro x e y) :
    A.project x = A.project y ∨ Step T (A.project x) (A.project y) := by
  cases e with
  | none => exact Or.inl (A.sound h)
  | some e => exact Or.inr (A.sound h).step

/-- Erase transport labels while preserving every interaction and its order. -/
def eraseTransport : List (Option Event.Label) → List Event.Label
  | [] => []
  | none :: es => eraseTransport es
  | some e :: es => e :: eraseTransport es

theorem eraseTransport_append (xs ys : List (Option Event.Label)) :
    eraseTransport (xs ++ ys) = eraseTransport xs ++ eraseTransport ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [List.cons_append, eraseTransport, ih,
      List.cons_append]

/-- Interaction work never exceeds the number of substrate micro-steps. -/
theorem eraseTransport_length_le (xs : List (Option Event.Label)) :
    (eraseTransport xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e <;> simp only [eraseTransport, List.length_cons] <;> omega

/-- A finite substrate execution, retaining transport and interaction labels. -/
inductive Trace (A : Substrate.{u} T) :
    A.State → List (Option Event.Label) → A.State → Prop where
  | nil (x) : Trace A x [] x
  | cons {x y z e es} : A.micro x e y → Trace A y es z → Trace A x (e :: es) z

variable {A : Substrate.{u} T} {x y z : A.State}

theorem Trace.append {xs ys : List (Option Event.Label)}
    (h : Trace A x xs y) (g : Trace A y ys z) : Trace A x (xs ++ ys) z := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact .cons hs (ih g)

/-- Every finite micro-run projects to exactly its nontransport interactions. -/
theorem Trace.project {es : List (Option Event.Label)} (h : Trace A x es y) :
    Event.Run T (A.project x) (eraseTransport es) (A.project y) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z e es hs rest ih =>
    cases e with
    | none =>
      have he := A.sound hs
      change A.project x = A.project y at he
      simpa only [eraseTransport, he] using ih
    | some e => exact .cons (A.sound hs) ih

/-- Interaction work of any finite micro-prefix is bounded by abstract work. -/
theorem Trace.work_bound (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF (A.project x)) (c : Event.Finishing T (A.project x))
    {es : List (Option Event.Label)} (h : Trace A x es y) :
    (eraseTransport es).length ≤ c.work ht hd hw := by
  rw [c.work_eq_length ht hd hw]
  exact (Steps.bound ht hd hw c.run.steps c.normal h.project.steps).1

/-- Every finishing projected execution agrees with asynchronous results and work. -/
theorem Trace.finishing_agrees (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF (A.project x)) (c : Event.Finishing T (A.project x))
    {es : List (Option Event.Label)} (h : Trace A x es y)
    (hn : Normal T (A.project y)) :
    A.project y = c.target ∧ (eraseTransport es).length = c.work ht hd hw := by
  have hh := Steps.unique ht hd hw c.run.steps c.normal h.project.steps hn
  exact ⟨hh.2, hh.1.trans (c.work_eq_length ht hd hw).symm⟩

/-- A trajectory records its micro-state and label at every clock. -/
structure Trajectory (A : Substrate.{u} T) where
  state : Nat → A.State
  label : Nat → Option Event.Label
  step : ∀ i, A.micro (state i) (label i) (state (i + 1))

/-- Every enabled abstract interaction is eventually performed. This is an
extra scheduling assumption; it is not established for disp [disp, section 4]. -/
def Fair (p : Trajectory A) : Prop :=
  ∀ i e, (∃ M, Event.LStep T (A.project (p.state i)) e M) →
    ∃ j, i ≤ j ∧ p.label j = some e

/-- Labels in a finite window of a trajectory. -/
def windowLabels (p : Trajectory A) (i : Nat) : Nat → List (Option Event.Label)
  | 0 => []
  | n + 1 => windowLabels p i n ++ [p.label (i + n)]

/-- Every finite window is an actual substrate trace. -/
theorem window_trace (p : Trajectory A) (i n : Nat) :
    Trace A (p.state i) (windowLabels p i n) (p.state (i + n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    simpa only [windowLabels, Nat.add_assoc] using
      ih.append (.cons (p.step (i + n)) (.nil _))

/-- Conditional liveness: fairness plus abstract weak normalization reaches
a normal projection after finitely many micro-steps, with no clock bound. -/
theorem fair_normalizes (ht : WellFormed T) (hd : Deterministic T)
    (p : Trajectory A) (hf : Fair p)
    (hw : WF (A.project (p.state 0)))
    (c : Event.Finishing T (A.project (p.state 0))) :
    ∃ j, Normal T (A.project (p.state j)) := by
  classical
  have go : ∀ n i (d : Event.Finishing T (A.project (p.state i))),
      d.events.length = n → WF (A.project (p.state i)) →
        ∃ j, i ≤ j ∧ Normal T (A.project (p.state j)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i d hlen hwi
      by_cases hn : Normal T (A.project (p.state i))
      · exact ⟨i, Nat.le_refl i, hn⟩
      · have hex : ∃ M, Step T (A.project (p.state i)) M := by
          exact Classical.not_forall.mp hn |>.imp (fun _ h => Classical.not_not.mp h)
        obtain ⟨M, hs⟩ := hex
        obtain ⟨e, he⟩ := Event.label_step hs
        obtain ⟨j, hij, hj⟩ := hf i e ⟨M, he⟩
        have hwindow := window_trace p i (j - i)
        have hidx : i + (j - i) = j := by omega
        rw [hidx] at hwindow
        have hp := hwindow.append (.cons (p.step j) (.nil _))
        have hr := hp.project
        have hpos : 0 < (eraseTransport
            (windowLabels p i (j - i) ++ [p.label j])).length := by
          rw [eraseTransport_append, hj]
          simp only [eraseTransport, List.length_append, List.length_cons,
            List.length_nil]
          omega
        obtain ⟨fs, hrest⟩ := d.complete ht hd hwi hr
        have hl := (Steps.unique ht hd hwi d.run.steps d.normal
          (hr.append hrest).steps d.normal).1
        have hlt : fs.length < n := by
          simp only [List.length_append] at hl
          omega
        let d' : Event.Finishing T (A.project (p.state (j + 1))) :=
          ⟨fs, d.target, hrest, d.normal⟩
        obtain ⟨k, hjk, hk⟩ := ih fs.length hlt (j + 1) d' rfl (hr.wf ht hwi)
        exact ⟨k, by omega, hk⟩
  obtain ⟨j, _, hj⟩ := go c.events.length 0 c rfl hw
  exact ⟨j, hj⟩

/-- A fair trajectory has a finite projected finishing prefix with the unique
abstract result and exactly intrinsic interaction work. -/
theorem fair_finishes (ht : WellFormed T) (hd : Deterministic T)
    (p : Trajectory A) (hf : Fair p)
    (hw : WF (A.project (p.state 0)))
    (c : Event.Finishing T (A.project (p.state 0))) :
    ∃ j, Normal T (A.project (p.state j)) ∧ A.project (p.state j) = c.target ∧
      (eraseTransport (windowLabels p 0 j)).length = c.work ht hd hw := by
  obtain ⟨j, hn⟩ := fair_normalizes ht hd p hf hw c
  have hp := window_trace p 0 j
  have hh := hp.finishing_agrees ht hd hw c (by simpa using hn)
  exact ⟨j, hn, by simpa using hh⟩

end TreeCalculus.Ix.Rounds
