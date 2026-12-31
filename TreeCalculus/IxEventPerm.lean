/-
# Events cannot repeat; finishing event lists are permutations

**`Run.nodup`** uses the ancestry antichain to prove that consumed agent
names can never reappear. **`Run.strip`** moves any initially enabled event
to the front of a finishing run, using the labelled diamond.
**`Run.perm`** proves permutation invariance of all finishing event lists.
**`event_invariance`** identifies event membership without choosing a strategy.

Not proved here. Causal compatibility sufficing for execution is left as an
explicit proposition in `IxEventOrder`. No infinite event structure is built.
-/
import TreeCalculus.IxEvent

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M F G : Net S}

/-- All possible ancestors of a consumed name are absent from the current net.
This stronger invariant prevents that name from being recreated later. -/
def Gone (N : Net S) (a : Name) : Prop :=
  ∀ n, (N.agents n).isSome → n ∉ a.ancestors

/-- A step preserves absence of every ancestor of a dead name. -/
theorem Gone.step {a : Name} (hg : Gone N a) (hs : Step T N M) : Gone M a := by
  cases hs with
  | @fire r c d hr hc hd hj ho =>
    intro n hn ha
    rcases fire_present_cases hn with ⟨_, _, hn⟩ | ⟨k, rfl, _⟩
    · exact hg n hn ha
    · exact hg c (by simp [hc])
        (Name.ancestors_trans (Name.left_mem_ancestors c d k) ha)

/-- Consuming the first agent eliminates every ancestor of its name. -/
theorem LStep.gone_left (hw : WF N) {e : Label} (hs : LStep T N e M) :
    Gone M e.1 := by
  cases hs with
  | @fire r a b hr he =>
    intro n hn ha
    rcases fire_present_cases hn with ⟨hna, _, hn⟩ | ⟨k, rfl, _⟩
    · exact hna (hw.tidy n a hn he.active.left ha)
    · have hh := Name.weight_le_of_ancestor ha
      simp only [Name.weight] at hh
      omega

/-- Every event in a run consumes an agent present at its own source; a name
whose ancestors have disappeared cannot occur as a left-hand event name. -/
theorem Run.not_mem_of_gone {a : Name} (hg : Gone N a) {es : List Label}
    (h : Run T N es F) {e : Label} (hea : e.1 = a) : e ∉ es := by
  induction h with
  | nil => simp
  | @cons N M F f fs hs ht ih =>
    intro hm
    rcases List.mem_cons.mp hm with hef | hm
    · subst f
      have hpres : (N.agents e.1).isSome := by
        cases hs with
        | fire hr he => exact he.active.left
      rw [hea] at hpres
      exact hg a hpres (Name.self_mem_ancestors a)
    · exact ih (hg.step hs.step) hm

/-- An event fires at most once in any finite run from a well-formed source. -/
theorem Run.nodup (ht : WellFormed T) (hw : WF N) {es : List Label}
    (h : Run T N es F) : es.Nodup := by
  induction h with
  | nil => exact .nil
  | cons hs rest ih =>
    exact List.nodup_cons.mpr
      ⟨rest.not_mem_of_gone (hs.gone_left hw) rfl, ih (hs.wf ht hw)⟩

/-- Any initially enabled event can be moved to the front of a finishing run.
The remaining list is obtained only by permutation and removal of that event. -/
theorem Run.strip (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {es : List Label} (h : Run T N es F) (hf : Normal T F)
    {e : Label} (hs : LStep T N e M) :
    ∃ fs, Run T M fs F ∧ es.Perm (e :: fs) := by
  induction h generalizing M with
  | nil => exact False.elim (hf _ hs.step)
  | @cons N A F f fs hfirst hrest ih =>
    by_cases he : f = e
    · subst f
      have hm := hfirst.deterministic hd hs
      subst M
      exact ⟨fs, hrest, .refl _⟩
    · obtain ⟨C, hac, hmc⟩ := labelled_diamond ht hd hw hfirst hs he
      obtain ⟨gs, hgs, hp⟩ := ih (hfirst.wf ht hw) hf hac
      exact ⟨f :: gs, .cons hmc hgs,
        (List.Perm.cons f hp).trans (List.Perm.swap e f gs)⟩

/-- All finishing event lists from the same well-formed source are permutations. -/
theorem Run.perm (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {es fs : List Label} (h : Run T N es F) (hf : Normal T F)
    (g : Run T N fs G) (hg : Normal T G) : es.Perm fs := by
  induction h generalizing G fs with
  | nil =>
    have hn := g.steps.of_normal hf
    have he : fs = [] := List.length_eq_zero_iff.mp hn.1
    subst fs
    exact .refl _
  | cons hs rest ih =>
    obtain ⟨gs, hgs, hp⟩ := g.strip ht hd hw hg hs
    exact (List.Perm.cons _ (ih (hs.wf ht hw) hf hgs hg)).trans hp.symm

/-- Intrinsic event membership: the event occurs in some finishing run. -/
def Occurs (T : Table S) (N : Net S) (e : Label) : Prop :=
  ∃ es F, Run T N es F ∧ Normal T F ∧ e ∈ es

/-- Every finishing run enumerates exactly the intrinsic events. -/
theorem event_invariance (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {es : List Label} (h : Run T N es F) (hf : Normal T F) (e : Label) :
    Occurs T N e ↔ e ∈ es := by
  constructor
  · rintro ⟨fs, G, hg, hG, hm⟩
    exact (hg.perm ht hd hw hG h hf).mem_iff.mp hm
  · intro hm
    exact ⟨es, F, h, hf, hm⟩

/-- Work is the cardinality of this repetition-free event enumeration. -/
def work (es : List Label) : Nat := es.length

/-- Event work agrees with every finishing length, independently of schedule. -/
theorem work_eq_length (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    {es : List Label} (h : Run T N es F) (hf : Normal T F)
    {n : Nat} (g : Steps T N n G) (hg : Normal T G) : work es = n :=
  (Steps.equal_lengths ht hd hw h.steps hf g hg).symm

end TreeCalculus.Ix.Event
