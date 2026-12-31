/-
# Exact span and maximal-parallel rounds of closed tree copying

**`copy_span`** proves that every finishing witness for `copyNet t` has span
`TC.treeDepth t + 1`. The plus one is essential: F2 gives a leaf depth zero,
whereas copying a leaf takes one event and one round. Tree levels provide the
upper schedule, and a longest chain of mandatory creation dependencies gives
the lower bound. **`copy_maximal_count`** transfers this equality to every
executable maximal-parallel normalization; **`copy_maximal_exists`** supplies
one such execution to the chosen reference normal form.

Not proved here. These are ideal net-event rounds; processor capacity,
communication, spatial routing and hardware cycles are separate models.
The next module instantiates bounded-processor schedules.
-/
import TreeCalculus.IxEventCopyOrder

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- Tree levels form an intrinsic causal schedule for a closed copy. -/
def copyLevelSchedule (t : Tree) (c : Finishing eagerTable (copyNet t)) :
    Causal.Schedule c.time where
  stage e := (copyLabelTree t).level e.val
  strict {a b} hc := (copyLabelTree t).below_level (copy_labels_nodup t)
    ((copy_causes_iff t a.property b.property).mp hc)

/-- **Copy span is the number of nodes on a longest root-to-leaf branch.** -/
theorem copy_span (t : Tree) (c : Finishing eagerTable (copyNet t)) :
    c.span eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) =
      treeDepth t + 1 := by
  apply Nat.le_antisymm
  · apply c.span_le_rounds eagerTable_wellFormed eagerTable_deterministic
      (copyNet_wf t) (copyLevelSchedule t c) (treeDepth t + 1)
    intro e
    have hh := (copyLabelTree t).level_le_depth ((copy_occurs_iff t e.val).mp e.property)
    exact Nat.lt_succ_of_le hh
  · classical
    let past := c.finitePast eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t)
    let weight : Label → Nat := fun e =>
      if he : Occurs eagerTable (copyNet t) e then Causal.depth past ⟨e, he⟩ else 0
    have strict : ∀ a ∈ (copyLabelTree t).labels false,
        ∀ b ∈ (copyLabelTree t).labels false,
        Causes eagerTable (copyNet t) a b → weight a < weight b := by
      intro a ha b hb hc
      have ha' := (copy_occurs_iff t a).mpr ha
      have hb' := (copy_occurs_iff t b).mpr hb
      simpa only [weight, dite_eq_left ha', dite_eq_left hb'] using
        (Causal.depth_strict past (d := ⟨a, ha'⟩) (e := ⟨b, hb'⟩) hc)
    have fits : ∀ a ∈ (copyLabelTree t).labels false,
        weight a < c.span eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) := by
      intro a ha
      have ha' := (copy_occurs_iff t a).mpr ha
      simpa only [weight, dite_eq_left ha', past] using
        c.depth_fits_span eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) ⟨a, ha'⟩
    have hh := (copyLabelTree t).height_lower (copy_parentCauses t) weight _ strict fits
    omega

/-- Every maximal-parallel copy execution has the tree's exact branch length. -/
theorem copy_maximal_count (t : Tree) {G : Net treeSig}
    (r : MaximalRounds eagerTable (copyNet t) G) (hn : Normal eagerTable G) :
    r.count = treeDepth t + 1 := by
  rw [r.count_eq_span (copyFinishing t) eagerTable_wellFormed
    eagerTable_deterministic (copyNet_wf t) hn, copy_span]

/-- An executable maximal-parallel copy reaches the chosen normal form in
exactly one round per tree level, including the root level. -/
theorem copy_maximal_exists (t : Tree) (c : Finishing eagerTable (copyNet t)) :
    ∃ r : MaximalRounds eagerTable (copyNet t) c.target, r.count = treeDepth t + 1 := by
  obtain ⟨r, hr⟩ := maximalRounds_span c eagerTable_wellFormed
    eagerTable_deterministic (copyNet_wf t)
  exact ⟨r, hr.trans (copy_span t c)⟩

end TreeCalculus.Ix.Event.Copy
