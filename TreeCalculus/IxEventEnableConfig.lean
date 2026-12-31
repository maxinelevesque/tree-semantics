/-
# Reachable configurations and order-independent co-enabled batches

**`Run.perm_target`** proves that two actual runs from a well-formed source
with permutation-equivalent event lists have exactly the same final net,
including scalar loops. **`Run.enabled_iff_causes`** characterizes enabled
events at every reachable configuration by its consumed labels and the
unchanged universal order. **`run_of_coenabled`** executes any finite distinct
list of initially enabled events, in its listed order. These facts make a
finite co-enabled batch independent of enumeration and make reachable net
configurations depend only on the set of events fired.

Not proved here. Infinite configurations and execution of processor-limited
schedules are not constructed. `IxEventRounds` adds finite maximal batches and
the equality between their iteration count and causal span.
-/
import TreeCalculus.IxEventEnable

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M F G : Net S}

/-- An initially enabled event appearing in a finite prefix can be moved to
the front without changing the order of its other labels or its target. -/
theorem Run.strip_prefix (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs : List Label} (hr : Run T N xs F)
    {e : Label} (hs : LStep T N e M) (he : e ∈ xs) :
    Run T M (xs.erase e) F := by
  induction hr generalizing M with
  | nil => simp at he
  | @cons N A F f fs hfirst rest ih =>
    by_cases hfe : f = e
    · subst f
      have hMA := hfirst.deterministic hd hs
      subst M
      simpa using rest
    · obtain ⟨C, hAC, hMC⟩ := labelled_diamond ht hd hw hfirst hs hfe
      have hem : e ∈ fs := (List.mem_cons.mp he).resolve_left (Ne.symm hfe)
      have htail := ih (hfirst.wf ht hw) hAC hem
      simpa [List.erase_cons, hfe] using Run.cons hMC htail

/-- The target of an actual run depends only on its fired events. Equality
includes the agent store, wiring, interface, and scalar-loop counter. -/
theorem Run.perm_target (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs ys : List Label} (hr : Run T N xs F)
    (hg : Run T N ys G) (hp : xs.Perm ys) : F = G := by
  induction hr generalizing ys G with
  | nil =>
    have hlen := hp.length_eq
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    cases hg
    rfl
  | cons hs rest ih =>
    have hperm := List.cons_perm_iff_perm_erase.mp hp
    exact ih (hs.wf ht hw) (hg.strip_prefix ht hd hw hs hperm.1) hperm.2

/-- Equal fired-event sets determine the same reachable net. Runs need not
finish; absence of repeated events converts set equality into a permutation. -/
theorem Run.same_events_target (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs ys : List Label} (hr : Run T N xs F)
    (hg : Run T N ys G) (hevents : ∀ e, e ∈ xs ↔ e ∈ ys) : F = G :=
  hr.perm_target ht hd hw hg
    ((List.perm_ext_iff_of_nodup (hr.nodup ht hw) (hg.nodup ht hw)).mpr hevents)

/-- A reachable event is enabled exactly when it occurs, has not fired, and
every universal strict cause belongs to the consumed prefix. -/
theorem Run.enabled_iff_causes (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) {xs : List Label} (hr : Run T N xs M)
    (e : Label) : (∃ F, LStep T M e F) ↔
      Occurs T N e ∧ e ∉ xs ∧
        ∀ a, Occurs T N a → Causes T N a e → a ∈ xs := by
  constructor
  · rintro ⟨F, hs⟩
    have hr' : Run T N (xs ++ [e]) F := hr.append (.cons hs (.nil _))
    have ho := hr'.occurs c ht hd hw (e := e) (by simp)
    have hdis := (List.nodup_append.mp (hr'.nodup ht hw)).2.2
    have hnot : e ∉ xs := fun he => hdis e he e (by simp) rfl
    refine ⟨ho, hnot, ?_⟩
    intro a _ hc
    have hp := hr'.prefix_order c ht hd hw (b := e) (by simp) hc
    rcases List.mem_append.mp hp.1 with ha | ha
    · exact ha
    · have heq : a = e := List.mem_singleton.mp ha
      subst a
      exact False.elim (c.causes_irrefl e hc)
  · rintro ⟨ho, hnot, hall⟩
    exact enabledAfterCauses c ht hd hw xs M hr e ho hnot hall

/-- Every finite distinct set of initially enabled labels executes in any
chosen order. Each later step is obtained by persistence, not assumed. -/
theorem run_of_coenabled (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) (xs : List Label) (hnd : xs.Nodup)
    (hen : ∀ e, e ∈ xs → ∃ F, LStep T N e F) : ∃ M, Run T N xs M := by
  induction xs generalizing N with
  | nil => exact ⟨N, .nil _⟩
  | cons e es ih =>
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨M, he⟩ := hen e (by simp)
    have hrest : ∀ f, f ∈ es → ∃ F, LStep T M f F := by
      intro f hf
      obtain ⟨G, hg⟩ := hen f (by simp [hf])
      have hne : e ≠ f := by intro h; subst f; exact hnd'.1 hf
      obtain ⟨C, hMC, _⟩ := labelled_diamond ht hd hw he hg hne
      exact ⟨C, hMC⟩
    obtain ⟨F, hf⟩ := ih (he.wf ht hw) hnd'.2 hrest
    exact ⟨F, .cons he hf⟩

end TreeCalculus.Ix.Event
