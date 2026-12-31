/-
# Context-general partial simulation of tree application

**`partial_apply`** simulates fuel exhaustion in arbitrary well-formed
contexts. Exhaustion at fuel `k` supplies at least `k + 1` interactions,
including when it occurs inside any S recursive call. **`treeFuelProgress`**
discharges the original compiled-prefix obligation.

Not proved here. Closed-term depth fuel and the exported adequacy corollaries
are handled separately; this module concerns tree application.
-/
import TreeCalculus.IxTreeAdequateS
import TreeCalculus.IxTreeAdequateSelectStem
import TreeCalculus.IxTreeAdequateSelectFork

namespace TreeCalculus.Ix.TC.Adequate

/-- An application facing a value always has an eager interaction. -/
theorem application_step {N : Net treeSig} {a : Name} {f : Tree} {fs : List Name}
    (ha : N.agents a = some .A) (hf : Region N (.principal a) f fs) :
    ∃ C, Step eagerTable N C := by
  cases hf.shape with
  | leaf hw hk => exact ⟨_, (show Enabled N ruleAL a _ from ⟨ha, hk, hw, .inl (by decide)⟩).step (by decide)⟩
  | stem hw hk _ => exact ⟨_, (show Enabled N ruleAS a _ from ⟨ha, hk, hw, .inl (by decide)⟩).step (by decide)⟩
  | fork hw hk _ _ => exact ⟨_, (show Enabled N ruleAF a _ from ⟨ha, hk, hw, .inl (by decide)⟩).step (by decide)⟩

/-- Fuel exhaustion gives a long local prefix, with no completed evaluation
premise. S is exposed as a circuit before invoking the induction hypothesis. -/
theorem partial_apply (k : Nat) : ∀ f x, PartialApply k f x := by
  induction k with
  | zero =>
    intro f x _ N a fs xs q _ ha hf _ _ _ _
    obtain ⟨C, hs⟩ := application_step ha hf
    exact ⟨1, C, by omega, Ars.Run.single hs⟩
  | succ k ih =>
    intro f z he N a fs zs q hw ha hf hz hn hq hout
    cases f with
    | leaf => cases he
    | stem u => cases he
    | fork u y =>
      cases u with
      | leaf => cases he
      | stem x =>
        obtain ⟨C, c, us, ys, hs, hi, _⟩ :=
          apply_fork_dispatch N a (.stem x) y z fs zs q hw ha hf hz hn hq hout
        obtain ⟨j, D, ds, hj, ht, hd, _⟩ := s_continuation x y z C c us ys zs q hi
        have fail : circuitFuel k
            (.app (.app (.value x) (.value z)) (.app (.value y) (.value z))) = none := by
          cases hfx : Tree.ap k x z <;> cases hfy : Tree.ap k y z <;>
            simp only [circuitFuel, hfx, hfy] <;>
            simpa only [Tree.ap, hfx, hfy] using he
        have hl := circuit_fuel_progress ih fail D q ds
          (ht.wf eagerTable_wellFormed hi.wf) hd
        exact ((hl.prepend ht).prepend hs).mono (by omega)
      | fork w x =>
        cases z with
        | leaf => cases he
        | stem u =>
          obtain ⟨C, c, us, ys, hs, hi, _⟩ :=
            apply_fork_dispatch N a (.fork w x) y (.stem u) fs zs q hw ha hf hz hn hq hout
          obtain ⟨D, d, ws, xs, ht, hd, _⟩ :=
            triage_fork_dispatch C c w x y (.stem u) us ys zs q hi
          obtain ⟨j, E, es, hj, hu, hc, _⟩ := select_stem_continuation w x y u D d ws xs ys zs q hd
          have fail : circuitFuel k (.app (.value x) (.value u)) = none := by
            simpa only [circuitFuel, Tree.ap] using he
          have hl := circuit_fuel_progress ih fail E q es
            (hu.wf eagerTable_wellFormed hd.wf) hc
          exact (((hl.prepend hu).prepend ht).prepend hs).mono (by omega)
        | fork u v =>
          obtain ⟨C, c, us, ys, hs, hi, _⟩ :=
            apply_fork_dispatch N a (.fork w x) y (.fork u v) fs zs q hw ha hf hz hn hq hout
          obtain ⟨D, d, ws, xs, ht, hd, _⟩ :=
            triage_fork_dispatch C c w x y (.fork u v) us ys zs q hi
          obtain ⟨j, E, es, hj, hu, hc, _⟩ := select_fork_continuation w x y u v D d ws xs ys zs q hd
          have fail : circuitFuel k (.app (.app (.value y) (.value u)) (.value v)) = none := by
            cases hy : Tree.ap k y u <;>
              simp only [circuitFuel, hy] <;>
              simpa only [Tree.ap, hy] using he
          have hl := circuit_fuel_progress ih fail E q es
            (hu.wf eagerTable_wellFormed hd.wf) hc
          exact (((hl.prepend hu).prepend ht).prepend hs).mono (by omega)

/-- The compiled tree evaluator has the requested exact prefix at every
exhausted fuel, by shortening the stronger context-general simulation. -/
theorem treeFuelProgress : TreeFuelProgress := by
  intro f x k he
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  have hl := partial_apply k f x he (compile f x) (.base 0)
    (ofTreeNames f 1) (ofTreeNames x (1 + (ofTree f).kinds.length)) (.free 0)
    (compile_wf f x) (compile_application f x) hf hx hn (compile_result_wire f x)
    (by intro c _; simp [Port.owner])
  exact (hl.mono (by omega)).take

end TreeCalculus.Ix.TC.Adequate
