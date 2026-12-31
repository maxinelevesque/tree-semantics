/-
# Executable maximal-parallel rounds and causal span

`MaximalRound` is an actual nonempty labelled run that fires exactly all labels
enabled at its source. `MaximalRounds` records finitely many such rounds,
including their intermediate nets. **`MaximalRounds.stage_eq_depth`** identifies
the execution round of each intrinsic event with its causal depth.
**`MaximalRounds.count_eq_span`** says that every such execution ending in a
normal form takes exactly the intrinsic span many rounds. **`maximalRounds_exists`**
constructs a terminating maximal-round execution from any finishing witness;
**`MaximalRound.target_unique`** makes each round independent of enumeration.

The least-stage proof uses the enabling characterization: an event omitted from a
maximal round is disabled there and has a strict cause. Thus each remaining
event has positive stage in every causal schedule, allowing that schedule to
be shifted down by one round. Actual sequential firings within a round retain
canonical names and all scalar loops.

Not proved here. This module concerns ideal simultaneous rounds, without
processor limits, transport costs, or a synchronous hardware implementation.
No infinite-round execution or tree-table copying theorem is constructed.
-/
import TreeCalculus.IxEventEnableConfig
import TreeCalculus.IxEventSpan

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M F : Net S}

/-- A nonempty execution of every event enabled at the round's source,
excluding events newly enabled during the round. -/
structure MaximalRound (T : Table S) (N : Net S) (events : List Label)
    (M : Net S) : Prop where
  run : Run T N events M
  nonempty : events ≠ []
  initial : ∀ e, e ∈ events ↔ ∃ F, LStep T N e F

/-- An executable finite sequence of maximal rounds, with all intermediate
nets and within-round label enumerations retained. -/
inductive MaximalRounds (T : Table S) : Net S → Net S → Type where
  | nil (N : Net S) : MaximalRounds T N N
  | cons {N M F : Net S} (events : List Label) (round : MaximalRound T N events M)
      (rest : MaximalRounds T M F) : MaximalRounds T N F

/-- Sequential event enumeration underlying a round execution. -/
def MaximalRounds.events : {N F : Net S} → MaximalRounds T N F → List Label
  | _, _, .nil _ => []
  | _, _, .cons xs _ rest => xs ++ rest.events

/-- Number of nonempty rounds in the execution. -/
def MaximalRounds.count : {N F : Net S} → MaximalRounds T N F → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.count + 1

/-- Zero-based execution round of a label. Only intrinsic events are used by
the theorems; the value at an absent label has no scheduling interpretation. -/
def MaximalRounds.stage : {N F : Net S} → MaximalRounds T N F → Label → Nat
  | _, _, .nil _, _ => 0
  | _, _, .cons xs _ rest, e => if e ∈ xs then 0 else rest.stage e + 1

/-- Forget round boundaries without changing the actual run. -/
theorem MaximalRounds.run (r : MaximalRounds T N F) : Run T N r.events F := by
  induction r with
  | nil => exact .nil _
  | cons xs round rest ih => exact round.run.append ih

/-- A terminating round execution is also a finishing computation. -/
def MaximalRounds.finishing (r : MaximalRounds T N F) (hn : Normal T F) :
    Finishing T N := ⟨r.events, F, r.run, hn⟩

/-- No event that can still occur was consumed in an earlier prefix. -/
theorem Run.occurs_not_mem (ht : WellFormed T) (hw : WF N)
    {xs : List Label} (hr : Run T N xs M) {e : Label} (ho : Occurs T M e) :
    e ∉ xs := by
  obtain ⟨ys, F, hy, _, he⟩ := ho
  have hdis := (List.nodup_append.mp ((hr.append hy).nodup ht hw)).2.2
  exact fun hx => hdis e hx e he rfl

/-- Unconsumed intrinsic events are exactly residual intrinsic events. -/
theorem Run.occurs_residual (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {xs : List Label} (hr : Run T N xs M)
    {e : Label} (he : e ∉ xs) (ho : Occurs T N e) : Occurs T M e := by
  obtain ⟨ys, hy⟩ := c.complete ht hd hw hr
  have hm := (event_invariance ht hd hw (hr.append hy) c.normal e).mp ho
  exact ⟨ys, c.target, hy, c.normal, (List.mem_append.mp hm).resolve_left he⟩

/-- Universal precedence also descends to residual events. Together with
`Run.causes_lift`, the residual order is the restricted original order. -/
theorem Run.causes_residual {xs : List Label} (hr : Run T N xs M)
    {a b : Label} (ha : a ∉ xs) (hb : b ∉ xs) (hc : Causes T N a b) :
    Causes T M a b := by
  intro ys F hy hn
  have hh := hc (xs ++ ys) F (hr.append hy) hn
  rw [List.idxOf_append, List.idxOf_append, ite_eq_right ha, ite_eq_right hb] at hh
  omega

/-- Execution rounds strictly respect universal operational precedence. -/
theorem MaximalRounds.stage_strict (r : MaximalRounds T N F)
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) (hn : Normal T F)
    {a b : Label} (ha : Occurs T N a) (hb : Occurs T N b)
    (hc : Causes T N a b) : r.stage a < r.stage b := by
  induction r with
  | nil N =>
    have hh := (event_invariance ht hd hw (.nil N) hn b).mp hb
    simp at hh
  | @cons N M F xs round rest ih =>
    let c := (MaximalRounds.cons xs round rest).finishing hn
    by_cases hbx : b ∈ xs
    · obtain ⟨B, hs⟩ := (round.initial b).mp hbx
      exact False.elim (c.initial_minimal ht hd hw hs a hc)
    · by_cases hax : a ∈ xs
      · simp [MaximalRounds.stage, hax, hbx]
      · have haM := round.run.occurs_residual c ht hd hw hax ha
        have hbM := round.run.occurs_residual c ht hd hw hbx hb
        have hcM := round.run.causes_residual hax hbx hc
        have hh := ih (round.run.wf ht hw) hn haM hbM hcM
        simpa [MaximalRounds.stage, hax, hbx] using hh

/-- Every event occurs before the number of rounds in the trace. -/
theorem MaximalRounds.stage_fits (r : MaximalRounds T N F)
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) (hn : Normal T F)
    {e : Label} (ho : Occurs T N e) : r.stage e < r.count := by
  induction r with
  | nil N =>
    have hh := (event_invariance ht hd hw (.nil N) hn e).mp ho
    simp at hh
  | @cons N M F xs round rest ih =>
    by_cases hex : e ∈ xs
    · simp [MaximalRounds.stage, MaximalRounds.count, hex]
    · let c := (MaximalRounds.cons xs round rest).finishing hn
      have heM := round.run.occurs_residual c ht hd hw hex ho
      have hh := ih (round.run.wf ht hw) hn heM
      simpa [MaximalRounds.stage, MaximalRounds.count, hex] using Nat.succ_lt_succ hh

/-- Greedy execution is pointwise below every strict causal schedule, even
when that schedule assigns arbitrary values to absent labels. -/
theorem MaximalRounds.stage_le_weight (r : MaximalRounds T N F)
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N) (hn : Normal T F)
    (weight : Label → Nat)
    (strict : ∀ a b, Occurs T N a → Occurs T N b → Causes T N a b → weight a < weight b)
    {e : Label} (ho : Occurs T N e) : r.stage e ≤ weight e := by
  induction r generalizing weight with
  | nil => exact Nat.zero_le _
  | @cons N M F xs round rest ih =>
    by_cases hex : e ∈ xs
    · simp [MaximalRounds.stage, hex]
    · let c := (MaximalRounds.cons xs round rest).finishing hn
      have positive : ∀ a, Occurs T M a → 0 < weight a := by
        intro a haM
        have hax := round.run.occurs_not_mem ht hw haM
        have haN := round.run.occurs_lift haM
        have hno : ¬ ∃ B, LStep T N a B := fun hh => hax ((round.initial a).mpr hh)
        have ham := (event_invariance ht hd hw c.run c.normal a).mp haN
        obtain ⟨b, hb, hc⟩ := enable_disabled_has_cause ht hd hw c.run c.normal ham hno
        have hbN : Occurs T N b := ⟨c.events, F, c.run, c.normal, hb⟩
        have hh := strict b a hbN haN hc
        omega
      have tailstrict : ∀ a b, Occurs T M a → Occurs T M b → Causes T M a b →
          weight a - 1 < weight b - 1 := by
        intro a b haM hbM hcM
        have hax := round.run.occurs_not_mem ht hw haM
        have hbx := round.run.occurs_not_mem ht hw hbM
        have hcN := round.run.causes_lift ht hd hw hax hbx hcM
        have hh := strict a b (round.run.occurs_lift haM) (round.run.occurs_lift hbM) hcN
        have hp := positive a haM
        omega
      have heM := round.run.occurs_residual c ht hd hw hex ho
      have hh := ih (round.run.wf ht hw) hn (fun a => weight a - 1) tailstrict heM
      have hp := positive e heM
      simp only [MaximalRounds.stage, ite_eq_right hex]
      omega

/-- Each event's actual maximal-parallel round equals its intrinsic depth. -/
theorem MaximalRounds.stage_eq_depth (r : MaximalRounds T N F)
    (c : Finishing T N) (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (hn : Normal T F) (e : Events T N) :
    r.stage e.val = Causal.depth (c.finitePast ht hd hw) e := by
  classical
  let p := c.finitePast ht hd hw
  let sched : Causal.Schedule c.time :=
    { stage := fun a => r.stage a.val
      strict := fun {a b} hc => r.stage_strict ht hd hw hn a.property b.property hc }
  have lower := Causal.depth_least p sched e
  let weight : Label → Nat := fun a => if ha : Occurs T N a then
    Causal.depth p ⟨a, ha⟩ else 0
  have strict : ∀ a b, Occurs T N a → Occurs T N b → Causes T N a b →
      weight a < weight b := by
    intro a b ha hb hc
    simpa only [weight, dite_eq_left ha, dite_eq_left hb] using
      (Causal.depth_strict p (d := ⟨a, ha⟩) (e := ⟨b, hb⟩) hc)
  have upper := r.stage_le_weight ht hd hw hn weight strict e.property
  have upper' : r.stage e.val ≤ Causal.depth p e := by
    simpa only [weight, dite_eq_left e.property] using upper
  exact Nat.le_antisymm upper' lower

/-- A nonempty trace has an event in its final round; empty trailing rounds
are excluded by `MaximalRound.nonempty`. -/
theorem MaximalRounds.last_event (r : MaximalRounds T N F)
    (ht : WellFormed T) (hw : WF N) (hn : Normal T F) (hr : r.count ≠ 0) :
    ∃ e, Occurs T N e ∧ r.stage e + 1 = r.count := by
  induction r with
  | nil => exact False.elim (hr rfl)
  | @cons N M F xs round rest ih =>
    by_cases hz : rest.count = 0
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil xs round.nonempty
      have ho : Occurs T N e := ⟨xs ++ rest.events, F, round.run.append rest.run,
        hn, List.mem_append_left _ he⟩
      exact ⟨e, ho, by simp [MaximalRounds.stage, MaximalRounds.count, he, hz]⟩
    · obtain ⟨e, he, hh⟩ := ih (round.run.wf ht hw) hn hz
      have hnot := round.run.occurs_not_mem ht hw he
      refine ⟨e, round.run.occurs_lift he, ?_⟩
      simp only [MaximalRounds.stage, MaximalRounds.count, ite_eq_right hnot]
      omega

/-- Every executable maximal-parallel normalization takes exactly span rounds,
independently of the within-round ordering and reference finishing run. -/
theorem MaximalRounds.count_eq_span (r : MaximalRounds T N F)
    (c : Finishing T N) (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (hn : Normal T F) : r.count = c.span ht hd hw := by
  apply Nat.le_antisymm
  · by_cases hz : r.count = 0
    · simp [hz]
    · obtain ⟨e, he, hh⟩ := r.last_event ht hw hn hz
      have hdpth := r.stage_eq_depth c ht hd hw hn ⟨e, he⟩
      have hfit := c.depth_fits_span ht hd hw ⟨e, he⟩
      calc
        r.count = r.stage e + 1 := hh.symm
        _ = Causal.depth (c.finitePast ht hd hw) ⟨e, he⟩ + 1 :=
          congrArg (fun n => n + 1) hdpth
        _ ≤ c.span ht hd hw := hfit
  · let sched : Causal.Schedule c.time :=
      { stage := fun e => r.stage e.val
        strict := fun {a b} hc => r.stage_strict ht hd hw hn a.property b.property hc }
    exact c.span_le_rounds ht hd hw sched r.count
      (fun e => r.stage_fits ht hd hw hn e.property)

/-- The target of one maximal round is independent of its event enumeration. -/
theorem MaximalRound.target_unique (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs ys : List Label} {G : Net S}
    (r : MaximalRound T N xs M) (s : MaximalRound T N ys G) : M = G := by
  apply r.run.perm_target ht hd hw s.run
  apply (List.perm_ext_iff_of_nodup (r.run.nodup ht hw) (s.run.nodup ht hw)).mpr
  intro e
  exact (r.initial e).trans (s.initial e).symm

/-- A nonnormal terminating source admits a nonempty executable maximal
round. Finiteness comes from its finishing event enumeration. -/
theorem maximalRound_exists (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (hn : ¬ Normal T N) :
    ∃ xs M, MaximalRound T N xs M := by
  classical
  let xs := c.events.filter (fun e => ∃ F, LStep T N e F)
  have initial : ∀ e, e ∈ xs ↔ ∃ F, LStep T N e F := by
    intro e
    simp only [xs, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · rintro ⟨M, hs⟩
      obtain ⟨ys, _, hp⟩ := c.run.strip ht hd hw c.normal hs
      exact ⟨hp.mem_iff.mpr (by simp), ⟨M, hs⟩⟩
  have hnonempty : xs ≠ [] := by
    intro hx
    apply hn
    intro M hs
    obtain ⟨e, he⟩ := label_step hs
    have hm := (initial e).mpr ⟨M, he⟩
    simp [hx] at hm
  have hnd : xs.Nodup := (c.run.nodup ht hw).filter _
  obtain ⟨M, hr⟩ := run_of_coenabled ht hd hw xs hnd (fun e he => (initial e).mp he)
  exact ⟨xs, M, ⟨hr, hnonempty, initial⟩⟩

/-- Maximal-parallel normalization exists whenever sequential normalization
does. No local finiteness or termination premise is hidden in the rounds. -/
theorem maximalRounds_exists (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : Nonempty (MaximalRounds T N c.target) := by
  classical
  have build : ∀ n (N : Net S) (c : Finishing T N), c.events.length = n →
      WF N → Nonempty (MaximalRounds T N c.target) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro N c hlen hw
      by_cases hn : Normal T N
      · have heq : c.target = N := (c.run.steps.of_normal hn).2
        rw [heq]
        exact ⟨.nil N⟩
      · obtain ⟨xs, M, round⟩ := maximalRound_exists c ht hd hw hn
        obtain ⟨ys, hy⟩ := c.complete ht hd hw round.run
        let d : Finishing T M := ⟨ys, c.target, hy, c.normal⟩
        have hp := ((round.run.append hy).perm ht hd hw c.normal c.run c.normal).length_eq
        have hpos : xs.length ≠ 0 := fun h => round.nonempty (List.length_eq_zero_iff.mp h)
        have hlt : ys.length < n := by
          simp only [List.length_append] at hp
          omega
        obtain ⟨rest⟩ := ih ys.length hlt M d rfl (round.run.wf ht hw)
        exact ⟨.cons xs round rest⟩
  exact build c.events.length N c rfl hw

/-- There is an executable maximal-parallel normalization using exactly the
intrinsic span many rounds. -/
theorem maximalRounds_span (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) :
    ∃ r : MaximalRounds T N c.target, r.count = c.span ht hd hw := by
  obtain ⟨r⟩ := maximalRounds_exists c ht hd hw
  exact ⟨r, r.count_eq_span c ht hd hw c.normal⟩

end TreeCalculus.Ix.Event
