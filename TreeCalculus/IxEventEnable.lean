/-
# All universal causes suffice to enable an interaction-net event

**`enabledAfterCauses`** establishes the frozen `EnabledAfterCauses` proposition
for every well-formed deterministic table and well-formed source admitting a
finishing run. **`linearExtension_realization`** consequently realizes every
linear extension of the unchanged universal operational order `Causes` as a
finishing run to the reference normal form.

The net-specific input is `backward_enabling`. A critical firing that enables
an otherwise disabled event must precede it in every run: persistence moves
the critical firing along a competing run, and backward enabling keeps the
event disabled until that firing occurs. Stripping initially enabled events
preserves the order of every other label, so these residual causes lift through
arbitrary prefixes. Every disabled occurring event therefore has a still
unfired universal cause. This rules out disjunctive enabling without weakening
`Causes` or adding assumptions to linear extensions.

Not proved here. Maximal-parallel rounds and their equality with causal span
require a separate executable-round construction. Infinite event structures,
processor bounds, and the tree-table copying example are outside this module.
-/
import TreeCalculus.IxEventEnableWire

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N M F : Net S}

/-- Deleting a third label preserves strict relative order. Absent labels use
the usual `idxOf = length` convention; no membership premise is required. -/
theorem enable_idxOf_erase {a b f : Label} (haf : a ≠ f) (hbf : b ≠ f)
    {xs : List Label} (h : (xs.erase f).idxOf a < (xs.erase f).idxOf b) :
    xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hgf : g = f
    · subst g
      simpa [List.idxOf_cons, Ne.symm haf, Ne.symm hbf] using h
    · rw [List.erase_cons_tail (by simpa using hgf)] at h
      by_cases hga : g = a
      · subst g
        by_cases hab : a = b
        · subst b; exact False.elim (Nat.lt_irrefl _ h)
        · simp [List.idxOf_cons, hab]
      · by_cases hgb : g = b
        · subst g; simp [List.idxOf_cons, hga] at h
        · have hh : (gs.erase f).idxOf a < (gs.erase f).idxOf b := by
            simpa [List.idxOf_cons, hga, hgb] using h
          simpa [List.idxOf_cons, hga, hgb] using ih hh

/-- Moving an enabled label to the front leaves every other label in its
original order, strengthening the frozen permutation-only strip lemma. -/
theorem Run.strip_erase (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs : List Label} (hr : Run T N xs F) (hn : Normal T F)
    {e : Label} (hs : LStep T N e M) : Run T M (xs.erase e) F := by
  induction hr generalizing M with
  | nil => exact False.elim (hn _ hs.step)
  | @cons N A F f fs hfirst rest ih =>
    by_cases hfe : f = e
    · subst f
      have hMA := hfirst.deterministic hd hs
      subst M
      simpa using rest
    · obtain ⟨C, hAC, hMC⟩ := labelled_diamond ht hd hw hfirst hs hfe
      have htail := ih (hfirst.wf ht hw) hn hAC
      simpa [List.erase_cons, hfe] using Run.cons hMC htail

/-- Universal precedence between unconsumed labels lifts across an initially
enabled step, because stripping that step changes no other relative order. -/
theorem enable_causes_lift_step (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {f a b : Label} (hs : LStep T N f M)
    (haf : a ≠ f) (hbf : b ≠ f) (hc : Causes T M a b) : Causes T N a b := by
  intro xs F hr hn
  have hstrip := hr.strip_erase ht hd hw hn hs
  exact enable_idxOf_erase haf hbf (hc _ _ hstrip hn)

/-- Residual universal causes lift through any run prefix that has consumed
neither of the two labels. -/
theorem Run.causes_lift (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs : List Label} (hr : Run T N xs M) {a b : Label}
    (ha : a ∉ xs) (hb : b ∉ xs) (hc : Causes T M a b) : Causes T N a b := by
  induction hr with
  | nil => exact hc
  | @cons N A M f fs hs rest ih =>
    have hna : a ≠ f ∧ a ∉ fs := by simpa only [List.mem_cons, not_or] using ha
    have hnb : b ≠ f ∧ b ∉ fs := by simpa only [List.mem_cons, not_or] using hb
    exact enable_causes_lift_step ht hd hw hs hna.1 hnb.1
      (ih (hs.wf ht hw) hna.2 hnb.2 hc)

/-- An event occurring after a prefix also occurs at its original source. -/
theorem Run.occurs_lift {xs : List Label} (hr : Run T N xs M) {e : Label}
    (he : Occurs T M e) : Occurs T N e := by
  obtain ⟨ys, F, hy, hn, hm⟩ := he
  exact ⟨xs ++ ys, F, hr.append hy, hn, List.mem_append_right _ hm⟩

/-- If firing `f` is critical for enabling `e`, every run containing `e`
places `f` earlier. Backward squares propagate criticality along competitors. -/
theorem enable_critical_precedes (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {f e : Label} {A : Net S} (hf : LStep T N f A)
    (he : ∃ B, LStep T A e B) (hne : f ≠ e)
    (hno : ¬ ∃ B, LStep T N e B) {xs : List Label}
    (hr : Run T N xs F) (hem : e ∈ xs) : xs.idxOf f < xs.idxOf e := by
  induction hr generalizing A with
  | nil => simp at hem
  | @cons N G F g gs hg rest ih =>
    by_cases hgf : g = f
    · subst g
      simp [List.idxOf_cons, hne]
    · by_cases hge : g = e
      · subst g; exact False.elim (hno ⟨_, hg⟩)
      · obtain ⟨C, hAC, hGC⟩ := labelled_diamond ht hd hw hf hg (Ne.symm hgf)
        obtain ⟨B, hAB⟩ := he
        obtain ⟨D, hCD, _⟩ := labelled_diamond ht hd (hf.wf ht hw) hAC hAB hge
        have hnoG : ¬ ∃ B, LStep T G e B := by
          intro hGE
          exact hno (backward_enabling ht hd hw hf hg (Ne.symm hgf) ⟨_, hAB⟩ hGE)
        have hmem : e ∈ gs := (List.mem_cons.mp hem).resolve_left (Ne.symm hge)
        have hh := ih (hg.wf ht hw) hGC ⟨D, hCD⟩ hnoG hmem
        simpa [List.idxOf_cons, hgf, hge] using hh

/-- A critical enabler of an occurring event is a universal operational cause. -/
theorem enable_critical_causes (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {f e : Label} (hf : LStep T N f M)
    (he : ∃ B, LStep T M e B) (hne : f ≠ e)
    (hno : ¬ ∃ B, LStep T N e B) (ho : Occurs T N e) : Causes T N f e := by
  intro xs F hr hn
  exact enable_critical_precedes ht hd hw hf he hne hno hr
    ((event_invariance ht hd hw hr hn e).mp ho)

/-- Every occurring event that is disabled has a strict universal cause in
the reference finishing list. This uses the net-specific backward square. -/
theorem enable_disabled_has_cause (ht : WellFormed T) (hd : Deterministic T)
    (hw : WF N) {xs : List Label} (hr : Run T N xs F) (hn : Normal T F)
    {e : Label} (hem : e ∈ xs) (hno : ¬ ∃ B, LStep T N e B) :
    ∃ a, a ∈ xs ∧ Causes T N a e := by
  classical
  induction hr with
  | nil => simp at hem
  | @cons N M F f fs hs rest ih =>
    have hfe : f ≠ e := by
      intro h; subst f; exact hno ⟨_, hs⟩
    have hmem : e ∈ fs := (List.mem_cons.mp hem).resolve_left (Ne.symm hfe)
    by_cases he : ∃ B, LStep T M e B
    · exact ⟨f, by simp, enable_critical_causes ht hd hw hs he hfe hno
        ⟨f :: fs, F, .cons hs rest, hn, hem⟩⟩
    · obtain ⟨a, ha, hc⟩ := ih (hs.wf ht hw) hn hmem he
      have hnot := (List.nodup_cons.mp ((Run.cons hs rest).nodup ht hw)).1
      have haf : a ≠ f := by intro h; subst a; exact hnot ha
      exact ⟨a, by simp [ha], enable_causes_lift_step ht hd hw hs haf (Ne.symm hfe) hc⟩

/-- **All strict universal causes having fired suffices to enable an event.**
The hypotheses are exactly checked deterministic table, WF source, and an
actual finishing witness; `Causes` retains its frozen definition. -/
theorem enabledAfterCauses (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : EnabledAfterCauses T N := by
  classical
  intro xs M hr e ho hnot hall
  apply Classical.byContradiction
  intro hno
  obtain ⟨ys, hy⟩ := c.complete ht hd hw hr
  have hfull := hr.append hy
  have hmem : e ∈ ys := by
    have hh := (event_invariance ht hd hw hfull c.normal e).mp ho
    exact (List.mem_append.mp hh).resolve_left hnot
  obtain ⟨a, ha, hc⟩ := enable_disabled_has_cause ht hd (hr.wf ht hw) hy c.normal hmem hno
  have hdis := (List.nodup_append.mp (hfull.nodup ht hw)).2.2
  have hna : a ∉ xs := fun hx => hdis a hx a ha rfl
  have hca := hr.causes_lift ht hd hw hna hnot hc
  have hoa : Occurs T N a := ⟨xs ++ ys, c.target, hfull, c.normal,
    List.mem_append_right _ ha⟩
  exact hna (hall a hoa hca)

/-- Every linear extension of universal operational causality is an actual
finishing run to the same normal form, without an extra enabling premise. -/
theorem linearExtension_realization (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : LinearExtensionRealization c :=
  realization_of_enabledAfterCauses c ht hd hw (enabledAfterCauses c ht hd hw)

/-- Finishing event lists are exactly the linear extensions of `Causes`. -/
theorem finishing_iff_linearExtension (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (xs : List Label) :
    Run T N xs c.target ↔ LinearExtension T N xs :=
  ⟨fun hr => hr.linearExtension ht hd hw c.normal,
    linearExtension_realization c ht hd hw xs⟩

end TreeCalculus.Ix.Event
