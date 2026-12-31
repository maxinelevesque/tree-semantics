/-
# The two compatibility checks are redundant after admission

Keep the actual programs and their costs. On arbitrary paired raw inputs
the success criteria are admission of both records, a positive A counter,
and (only for history selection) a third history entry.
-/
import TreeCalculus.GatFormationPushLocality

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gfp5ExtOps (c x : Bool) : List Ctx :=
  [[gnpSort, gnpSort], gnpSignalArity c, gnpSignalArity x]

theorem gfp5_history (ea eb : gfpxData) (hb : gfpxInvariant eb)
    (e : gnpRepeatEvidence) (he : e ∈ eb.history) :
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e.2.1) e.2.2 = true := by
  have hv := hb.2 e he
  let xs := gfp5ExtOps ea.choice ea.fresh
  have h : check (gfp5Pres xs) (gnpReceivedJ e.2.1) e.2.2 = true := by
    cases hl : e.1 <;> rw [hl] at hv
    · rw [gfp5_received xs [[gnpSort, gnpSort]]]
      exact hv
    · rw [gfp5_received xs [[gnpSort, gnpSort], []]]
      exact hv
  exact h

theorem gfp5_current (ea eb : gfpxData) (hb : gfpxInvariant eb) :
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true :=
  (gfp5_received (gfp5ExtOps ea.choice ea.fresh) (gfp5ExtOps eb.choice eb.fresh)
    eb.bit eb.certificate).trans hb.1

theorem gfp5_gate4 (ka kb : Nat) (ea eb : gfpxData) (hb : gfpxInvariant eb) (Q : Tree)
    (e₁ e₂ e : gnpRepeatEvidence) (tail : List gnpRepeatEvidence)
    (hh : eb.history = e₁ :: e₂ :: e :: tail) :
    ∃ k, Tree.EvalC gfphAccept (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q) Tree.tt k := by
  obtain ⟨k, h⟩ := gfph_accept ka ea kb eb Q e₁ e₂ e tail hh
  rw [gfp5_history ea eb hb e (by rw [hh]; simp)] at h
  exact ⟨k, h⟩

theorem gfp5_gate3 (ka kb : Nat) (ea eb : gfpxData) (hb : gfpxInvariant eb) (Q : Tree) :
    ∃ k, Tree.EvalC gfpsVerdict (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q) Tree.tt k := by
  obtain ⟨k, h⟩ := gfps_verdict ka ea kb eb Q
  rw [gfp5_current ea eb hb] at h
  exact ⟨k, h⟩

/-- The readiness predicate mentions no compatibility verdict or execution. -/
def gfp5Ready (history : Bool) (EA EB : Tree) : Prop :=
  ∃ ka kb ea eb, EA = gfpxCode (ka + 1) ea ∧ gfpxInvariant ea ∧
    EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧ (history = true → gfphLong eb.history = true)

def gfp5Installer (history : Bool) := if history then gfphInstall else gfpiInstall

theorem gfp5_ready_run {history : Bool} {EA EB : Tree} (Q : Tree)
    (h : gfp5Ready history EA EB) :
    ∃ D k, Tree.EvalC (gfp5Installer history) (.fork (.fork EA EB) Q)
      (.fork (.fork D EB) Q) k := by
  obtain ⟨ka, kb, ea, eb, rfl, ha, rfl, hb, hl⟩ := h
  cases history with
  | false => exact ⟨_, gfpi_install_served ka kb ea eb ha hb (gfp5_current ea eb hb) Q⟩
  | true =>
    obtain ⟨a, b, e, tail, hh⟩ := gfph_long_sound eb.history (hl rfl)
    exact ⟨_, gfph_install_served ka kb ea eb ha hb a b e tail hh
      (gfp5_history ea eb hb e (by rw [hh]; simp)) Q⟩

/-- Even when the raw records do not decode, refusal is exactly failure
of readiness. Both the output and count belong to the unchanged program. -/
theorem gfp5_classify (history : Bool) (EA EB Q : Tree) :
    let I := Tree.fork (.fork EA EB) Q
    ∃ O n, Tree.EvalC (gfp5Installer history) I O n ∧
      (∀ Y k, Tree.EvalC (gfp5Installer history) I Y k → Y = O ∧ k = n) ∧
      (O = .stem I ↔ ¬ gfp5Ready history EA EB) ∧
      ((∃ D, O = .fork (.fork D EB) Q) ↔ gfp5Ready history EA EB) := by
  intro I
  have total : ∃ O n, Tree.EvalC (gfp5Installer history) I O n ∧
      (gfp5Ready history EA EB ∨ O = .stem I) := by
    cases history with
    | false =>
      obtain ⟨O, n, run, h⟩ := gfpi_install_allraw EA EB Q
      refine ⟨O, n, run, ?_⟩
      rcases h with ⟨ka, ea, kb, eb, ha, hva, hb, hvb, _, _⟩ | ⟨stop, _⟩
      · exact .inl ⟨ka, kb, ea, eb, ha, hva, hb, hvb, by simp⟩
      · exact .inr stop
    | true =>
      obtain ⟨O, n, run, h⟩ := gfph_install_allraw EA EB Q
      refine ⟨O, n, run, ?_⟩
      rcases h with ⟨ka, ea, kb, eb, _, _, _, _, ha, hva, hb, hvb, hh, _, _⟩ | ⟨stop, _⟩
      · exact .inl ⟨ka, kb, ea, eb, ha, hva, hb, hvb, fun _ => by rw [hh]; rfl⟩
      · exact .inr stop
  obtain ⟨O, n, run, outcome⟩ := total
  refine ⟨O, n, run, fun _ _ h => h.det run, ?_⟩
  by_cases h : gfp5Ready history EA EB
  · obtain ⟨D, _, hs⟩ := gfp5_ready_run Q h
    rw [(run.det hs).1]
    exact ⟨⟨(by intro he; cases he), fun hn => (hn h).elim⟩, ⟨fun _ => h, fun _ => ⟨D, rfl⟩⟩⟩
  · rw [outcome.resolve_left h]
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨(by rintro ⟨_, he⟩; cases he), fun hy => (h hy).elim⟩⟩

end TreeCalculus.Gat
