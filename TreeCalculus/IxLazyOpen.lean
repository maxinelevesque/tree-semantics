/-
# The exact eager configuration exposed by root forcing

**`Demand.opened_spec`** locates the two original value regions after the
actual D/P demand, its newly started A, the retained D, the spare E, and all
three driver wires. Its `LocalChange` field records exact support replacement
and preservation of every external wire, interface, and scalar loop.
The proof reuses the eager region reconnection and local surgery machinery
on the port-compatible surrogate from `IxLazyDemand`.

Not proved here. This is one forcing interaction and its graph certificate,
not an evaluation theorem. Inputs here are tree values; it does not discharge
the analogous obligations for suspended children or a call-by-need S rule.
-/
import TreeCalculus.IxLazyDemand
import TreeCalculus.IxTreeDispatch

namespace TreeCalculus.Ix.Lazy.Demand

/-- Complete local interface for the eager phase after opening the root P. -/
structure OpenedSpec (f x : Tree) : Prop where
  apply_kind : (opened f x).agents application = some .A
  duplicate_kind : (opened f x).agents duplicator = some .D
  erase_kind : (opened f x).agents (.base 1) = some .E
  function : TC.Region (opened f x) (.principal application) f (functionNames f)
  argument : TC.Region (opened f x) (.auxiliary application 0) x (argumentNames f x)
  distinct : (application :: (functionNames f ++ argumentNames f x)).Nodup
  result : (opened f x).wire (.principal duplicator) = some (.auxiliary application 1)
  output : (opened f x).wire (.free 0) = some (.auxiliary duplicator 0)
  spare : (opened f x).wire (.principal (.base 1)) = some (.auxiliary duplicator 1)
  change : TC.LocalChange (surrogate f x) (opened f x)
    (.base 0 :: .base 1 :: .base 2 :: (functionNames f ++ argumentNames f x))
    (.base 1 :: duplicator :: application :: (functionNames f ++ argumentNames f x))

/-- The actual forcing configuration has the advertised local interface. -/
theorem opened_spec (f x : Tree) : OpenedSpec f x := by
  have hw := surrogate_wf f x
  have hen := enabled f x
  have hpa := hen.active.left
  have hd := distinct f x
  have hn0 := (List.nodup_cons.mp hd).1
  have hn2 := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2).1
  have hnd := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2).2
  have away : ∀ c ∈ functionNames f ++ argumentNames f x, c ≠ .base 0 ∧ c ≠ .base 2 := by
    intro c hc
    exact ⟨fun he => hn0 (by simp [← he, hc]), fun he => hn2 (he ▸ hc)⟩
  obtain ⟨hf, hx⟩ := regions f x
  have oldF : TC.RegionShape (surrogate f x) (openRule.oldAux (.base 0) (.base 2) 2)
      f (functionNames f) := by
    simpa [openRule, Rule.oldAux, TC.treeSig] using hf
  have oldX : TC.RegionShape (surrogate f x) (openRule.oldAux (.base 0) (.base 2) 3)
      x (argumentNames f x) := by
    simpa [openRule, Rule.oldAux, TC.treeSig] using hx
  have newF := oldF.reconnect_frame (k := 0) (j := 0) hw openRule_wf hen
    (fun c hc => away c (List.mem_append_left _ hc)) (by decide) (by decide)
  have newX := oldX.reconnect_frame (k := 0) (j := 1) hw openRule_wf hen
    (fun c hc => away c (List.mem_append_right _ hc)) (by decide) (by decide)
  have newA : (opened f x).agents application = some .A :=
    fire_agents_created (surrogate f x) openRule (.base 0) (.base 2) 0
  have newD : (opened f x).agents duplicator = some .D :=
    fire_agents_created (surrogate f x) openRule (.base 0) (.base 2) 1
  have newE : (opened f x).agents (.base 1) = some .E := by
    rw [opened, fire_agents_old hw hpa (by change (some TC.Kind.E).isSome; rfl)
      (by decide) (by decide)]
    rfl
  have result : (opened f x).wire (.principal duplicator) =
      some (.auxiliary application 1) :=
    TC.fire_cell_to_cell (b := .base 2) (k := 1) (j := 0) (l := 0) (i := 2)
      hw openRule_wf hpa (by decide)
  have oldOut : (surrogate f x).wire (openRule.oldAux (.base 0) (.base 2) 0) =
      some (.free 0) := by
    change (surrogate f x).wire (.auxiliary (.base 0) 0) = some (.free 0)
    exact hw.wiring.reverse (edge f x (by simp [links]))
  have oldSpare : (surrogate f x).wire (openRule.oldAux (.base 0) (.base 2) 1) =
      some (.principal (.base 1)) := by
    change (surrogate f x).wire (.auxiliary (.base 0) 1) = some (.principal (.base 1))
    exact hw.wiring.reverse (edge f x (by simp [links]))
  have output : (opened f x).wire (.free 0) = some (.auxiliary duplicator 0) :=
    TC.fire_boundary_to_cell (i := 0) (k := 1) (j := 1)
      hw openRule_wf hen (by decide) oldOut (by decide) (by decide)
  have spare : (opened f x).wire (.principal (.base 1)) =
      some (.auxiliary duplicator 1) :=
    TC.fire_boundary_to_cell (i := 1) (k := 1) (j := 2)
      hw openRule_wf hen (by decide) oldSpare (by decide) (by decide)
  have hloops : (opened f x).loops = (surrogate f x).loops := by
    apply TC.fire_no_loops_external hw openRule_wf hen rfl
    intro i hi
    have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
    rcases ei with rfl | rfl | rfl | rfl
    · exact ⟨.free 0, oldOut, by decide⟩
    · exact ⟨.principal (.base 1), oldSpare, by decide⟩
    · obtain ⟨c, hc, hm⟩ := oldF.root_exists
      exact ⟨.principal c, hc, by
        simpa only [Port.owner, Option.some.injEq, not_or] using
          away c (List.mem_append_left _ hm)⟩
    · obtain ⟨c, hc, hm⟩ := oldX.root_exists
      exact ⟨.principal c, hc, by
        simpa only [Port.owner, Option.some.injEq, not_or] using
          away c (List.mem_append_right _ hm)⟩
  have hc := (TC.fire_localChange hw openRule_wf hen hloops).keep
    (kept := .base 1 :: (functionNames f ++ argumentNames f x)) (by
      intro c hm
      rcases List.mem_cons.mp hm with rfl | hm
      · change ((opened f x).agents (.base 1)).isSome
        rw [newE]; rfl
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newF.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newX.producers c hm
          rw [hk]; rfl)
  have hc' : TC.LocalChange (surrogate f x) (opened f x)
      (.base 0 :: .base 1 :: .base 2 :: (functionNames f ++ argumentNames f x))
      (.base 1 :: duplicator :: application :: (functionNames f ++ argumentNames f x)) := by
    have alloc : TC.createdNames openRule (.base 0) (.base 2) = [application, duplicator] := rfl
    rw [alloc] at hc
    apply hc.congr <;> intro c <;>
      simp [List.mem_append, or_comm, or_left_comm]
  refine ⟨newA, newD, newE, ?_, ?_, ?_, result, output, spare, hc'⟩
  · exact newF.at_consumer (List.nodup_append.mp hnd).1 newA rfl rfl
  · exact newX.at_consumer (List.nodup_append.mp hnd).2.1 newA rfl rfl
  · apply List.nodup_cons.mpr
    refine ⟨?_, hnd⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hf.fresh_not_mem hw hpa 0 hm
    · exact hx.fresh_not_mem hw hpa 0 hm

end TreeCalculus.Ix.Lazy.Demand
