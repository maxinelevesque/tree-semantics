/-
# Intrinsic causal order of a terminating interaction-net computation

`Causes T N a b` means that a precedes b in every finishing labelled run.
This operational definition includes enabling by rewiring between old agents:
it does not restrict causes to the parents recorded in newly created names.
The event carrier `Events T N` uses intrinsic membership `Occurs`.
A `Finishing` witness supplies a finite enumeration, not a chosen causal order.
**`Finishing.time`** is a strict, well-founded causal time, and
**`Finishing.finitePast`** enumerates exactly its predecessors.
**`Run.linearExtension`** proves the forward direction for finishing runs;
**`Run.prefix_order`** proves predecessor closure and order for arbitrary runs
from a source with a finishing witness.

Not proved here. `LinearExtensionRealization` states the missing converse
precisely. In particular `EnabledAfterCauses`, the assertion that firing all
strict causes suffices to enable an event, has not been established. Therefore
causal schedules below must not yet be identified with executable net rounds.
`realization_of_enabledAfterCauses` reduces the converse to exactly that open
enabling characterization, without assuming it in the event structure.
The maximal-parallel round characterization is also open. The definition is
inspired by the conflict-free event-structure proposal in lit-categorical
section 3.6, but is not a claim that its completeness has been proved.
-/
import TreeCalculus.IxEventPerm
import TreeCalculus.CausalLob

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M F : Net S}

/-- A finite terminating computation, with its actual ordered labels. -/
structure Finishing (T : Table S) (N : Net S) where
  events : List Label
  target : Net S
  run : Run T N events target
  normal : Normal T target

/-- The intrinsic carrier, independent of a reference finishing run. -/
abbrev Events (T : Table S) (N : Net S) := {e : Label // Occurs T N e}

/-- Universal operational precedence, including causes acting only on wires.

Meaningful only between occurring events of a net with a finishing run, which
is how `Finishing.time` uses it. Without a finishing run it holds vacuously
(even reflexively); with one, an occurring label "causes" every absent label,
since `idxOf` of an absent label is the list length. When a net has a single
finishing event list, `Causes` is that list's total order; this is the right
reading, since two distinct co-enabled events would commute (`labelled_diamond`)
and give two finishing lists. -/
def Causes (T : Table S) (N : Net S) (a b : Label) : Prop :=
  ∀ (es : List Label) (F : Net S), Run T N es F → Normal T F →
    es.idxOf a < es.idxOf b

/-- A linear extension enumerates every event once and respects all causes. -/
def LinearExtension (T : Table S) (N : Net S) (es : List Label) : Prop :=
  es.Nodup ∧ (∀ e, e ∈ es ↔ Occurs T N e) ∧
    ∀ a b, Occurs T N a → Occurs T N b → Causes T N a b → es.idxOf a < es.idxOf b

/-- Every finishing run lists every event exactly once in causal order. -/
theorem Run.linearExtension (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {es : List Label} (h : Run T N es F) (hf : Normal T F) :
    LinearExtension T N es :=
  ⟨h.nodup ht hw, fun e => (event_invariance ht hd hw h hf e).symm,
    fun _ _ _ _ hc => hc es F h hf⟩

/-- The reference run bounds all causal chains by its event positions. -/
theorem Finishing.causes_rank (c : Finishing T N) {a b : Label}
    (h : Causes T N a b) : c.events.idxOf a < c.events.idxOf b :=
  h c.events c.target c.run c.normal

/-- Universal precedence is irreflexive when a finishing run exists. -/
theorem Finishing.causes_irrefl (c : Finishing T N) (e : Label) : ¬ Causes T N e e :=
  fun h => Nat.lt_irrefl _ (c.causes_rank h)

/-- Universal precedence is transitive. -/
theorem causes_trans {a b d : Label} (h : Causes T N a b) (g : Causes T N b d) :
    Causes T N a d := fun es F hr hf => Nat.lt_trans (h es F hr hf) (g es F hr hf)

/-- Strict partial order, well founded by any one terminating event list. -/
def Finishing.time (c : Finishing T N) : Causal.Time (Events T N) where
  lt a b := Causes T N a.val b.val
  irrefl a := c.causes_irrefl a.val
  trans h g := causes_trans h g
  wf := Subrelation.wf
    (fun {a b} (h : Causes T N a.val b.val) => c.causes_rank h)
    (InvImage.wf (fun a : Events T N => c.events.idxOf a.val) Nat.lt_wfRel.wf)

/-- Every finite prefix extends to the same normal form as the reference run. -/
theorem Finishing.complete (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {es : List Label} (h : Run T N es M) :
    ∃ fs, Run T M fs c.target := by
  have hb := Steps.bound ht hd hw c.run.steps c.normal h.steps
  obtain ⟨fs, hf, _⟩ := label_run hb.2
  exact ⟨fs, hf⟩

/-- Every event fired in any prefix belongs to the intrinsic carrier. -/
theorem Run.occurs (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {es : List Label} (h : Run T N es M)
    {e : Label} (he : e ∈ es) : Occurs T N e := by
  obtain ⟨fs, hf⟩ := c.complete ht hd hw h
  exact ⟨es ++ fs, c.target, h.append hf, c.normal, List.mem_append_left _ he⟩

/-- A run prefix contains every strict cause of each event it fires, and
places that cause earlier. This covers finite runs that have not finished. -/
theorem Run.prefix_order (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {es : List Label} (h : Run T N es M)
    {a b : Label} (hb : b ∈ es) (hc : Causes T N a b) :
    a ∈ es ∧ es.idxOf a < es.idxOf b := by
  obtain ⟨fs, hf⟩ := c.complete ht hd hw h
  have hp := hc (es ++ fs) c.target (h.append hf) c.normal
  have hbl := List.idxOf_lt_length_of_mem hb
  rw [List.idxOf_append, List.idxOf_append, ite_eq_left hb] at hp
  by_cases ha : a ∈ es
  · rw [ite_eq_left ha] at hp
    exact ⟨ha, hp⟩
  · rw [ite_eq_right ha] at hp
    omega

/-- Every initially enabled event is minimal in the operational order. -/
theorem Finishing.initial_minimal (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {e : Label} (hs : LStep T N e M)
    (a : Label) : ¬ Causes T N a e := by
  obtain ⟨fs, hr, _⟩ := c.run.strip ht hd hw c.normal hs
  intro hc
  have hh := hc (e :: fs) c.target (.cons hs hr) c.normal
  simp at hh

/-- Exhaustive intrinsic event enumeration derived from a finishing witness. -/
def Finishing.enumerate (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : List (Events T N) :=
  c.events.attach.map fun e =>
    ⟨e.val, (event_invariance ht hd hw c.run c.normal e.val).mpr e.property⟩

/-- No intrinsic event is missing from the finite enumeration. -/
theorem Finishing.mem_enumerate (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (e : Events T N) :
    e ∈ c.enumerate ht hd hw := by
  have he := (event_invariance ht hd hw c.run c.normal e.val).mp e.property
  apply List.mem_map.mpr
  exact ⟨⟨e.val, he⟩, List.mem_attach _ _, Subtype.ext rfl⟩

/-- The event carrier is enumerated without repetition. -/
theorem Finishing.enumerate_nodup (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : (c.enumerate ht hd hw).Nodup := by
  have hv : (c.enumerate ht hd hw).map Subtype.val = c.events := by
    simp only [Finishing.enumerate, List.map_map]
    change c.events.attach.map Subtype.val = c.events
    exact List.attach_map_subtype_val _
  apply List.Pairwise.of_map (R := fun a b : Events T N => a ≠ b)
    (S := fun a b : Label => a ≠ b) Subtype.val
    (fun _ _ hne heq => hne (congrArg Subtype.val heq))
  rw [hv]
  exact c.run.nodup ht hw

/-- The number of enumerated intrinsic events equals the finishing work. -/
theorem Finishing.enumerate_length (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) :
    (c.enumerate ht hd hw).length = work c.events := by
  simp [Finishing.enumerate, work]

/-- Cardinality of the intrinsic event carrier, counted by its exhaustive,
repetition-free finite enumeration. -/
def Finishing.work (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : Nat :=
  (c.enumerate ht hd hw).length

/-- Intrinsic event cardinality is the exact number of steps in the witness. -/
theorem Finishing.work_eq_length (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : c.work ht hd hw = c.events.length :=
  c.enumerate_length ht hd hw

/-- Event cardinality is independent of the terminating reference run. -/
theorem Finishing.work_independent (c d : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : c.work ht hd hw = d.work ht hd hw := by
  rw [c.work_eq_length ht hd hw, d.work_eq_length ht hd hw]
  exact (c.run.perm ht hd hw c.normal d.run d.normal).length_eq

/-- Intrinsic work agrees with the length of any finishing W1 run. -/
theorem Finishing.work_eq_steps (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {G : Net S} {n : Nat}
    (g : Steps T N n G) (hg : Normal T G) : c.work ht hd hw = n :=
  (c.enumerate_length ht hd hw).trans (TreeCalculus.Ix.Event.work_eq_length ht hd hw c.run c.normal g hg)

/-- Exact finite causal past; classical filtering decides universal precedence. -/
noncomputable def Finishing.finitePast (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : Causal.FinitePast c.time := by
  classical
  exact
    { preds := fun e => (c.enumerate ht hd hw).filter (fun d => c.time.lt d e)
      mem_iff := fun d e => by simp [c.mem_enumerate ht hd hw d] }

/-- Open completeness target: every causally compatible permutation executes
and terminates at the reference normal form. This is a proposition, not an
assumed theorem or a field of `Finishing`. -/
def LinearExtensionRealization (c : Finishing T N) : Prop :=
  ∀ es, LinearExtension T N es → Run T N es c.target

/-- Missing enabling characterization, stated for every reachable prefix.
It explicitly includes enabling caused by rewiring: no creation-name premise
appears. It is not assumed in any proved event-order or span result. -/
def EnabledAfterCauses (T : Table S) (N : Net S) : Prop :=
  ∀ (es : List Label) (M : Net S), Run T N es M →
    ∀ e, Occurs T N e → e ∉ es →
      (∀ a, Occurs T N a → Causes T N a e → a ∈ es) →
      ∃ F, LStep T M e F

/-- Causal compatibility ensures every predecessor of the next event already
lies in the prefix. This is the combinatorial part of the open converse. -/
theorem linearExtension_prefix {pre post : List Label} {e : Label}
    (hl : LinearExtension T N (pre ++ e :: post)) :
    e ∉ pre ∧ ∀ a, Occurs T N a → Causes T N a e → a ∈ pre := by
  have hdis := (List.nodup_append.mp hl.1).2.2
  have hnot : e ∉ pre := by
    intro he
    exact hdis e he e (by simp) rfl
  refine ⟨hnot, ?_⟩
  intro a ha hcause
  have he : Occurs T N e := (hl.2.1 e).mp (by simp)
  have hh := hl.2.2 a e ha he hcause
  rw [List.idxOf_append, List.idxOf_append, ite_eq_right hnot,
    List.idxOf_cons_self] at hh
  by_cases hp : a ∈ pre
  · exact hp
  · rw [ite_eq_right hp] at hh
    omega

/-- The missing enabling theorem would suffice for the full converse.
No enabling hypothesis is hidden in `LinearExtension` or `Finishing`. -/
theorem realization_of_enabledAfterCauses (c : Finishing T N)
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (henable : EnabledAfterCauses T N) : LinearExtensionRealization c := by
  intro es hes
  have extend : ∀ (post pre : List Label) (M : Net S),
      LinearExtension T N (pre ++ post) → Run T N pre M →
      ∃ F, Run T M post F := by
    intro post
    induction post with
    | nil => intro pre M _ _; exact ⟨M, .nil _⟩
    | cons e post ih =>
      intro pre M hl hr
      have hp := linearExtension_prefix hl
      have he : Occurs T N e := (hl.2.1 e).mp (by simp)
      obtain ⟨K, hk⟩ := henable pre M hr e he hp.1 hp.2
      have hr' : Run T N (pre ++ [e]) K := hr.append (.cons hk (.nil _))
      have hl' : LinearExtension T N ((pre ++ [e]) ++ post) := by
        simpa [List.append_assoc] using hl
      obtain ⟨F, hf⟩ := ih (pre ++ [e]) K hl' hr'
      exact ⟨F, .cons hk hf⟩
  obtain ⟨F, hr⟩ := extend es [] N (by simpa using hes) (.nil _)
  obtain ⟨rest, hrest⟩ := c.complete ht hd hw hr
  have hfull := (hr.append hrest).nodup ht hw
  have hempty : rest = [] := by
    cases rest with
    | nil => rfl
    | cons e rest =>
      have he := (hr.append hrest).occurs c ht hd hw
        (e := e) (by simp)
      have hmem := (hes.2.1 e).mpr he
      exact False.elim ((List.nodup_append.mp hfull).2.2 e hmem e (by simp) rfl)
  rw [hempty] at hrest
  cases hrest
  exact hr

end TreeCalculus.Ix.Event
