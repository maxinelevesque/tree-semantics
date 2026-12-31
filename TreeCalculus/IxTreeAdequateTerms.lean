/-
# Unconditional progress for closed-term depth fuel

**`termFuelProgress`** proves the original depth-fuel obligation, without
changing `termFuel`. Uniform circuit prefixes first establish existence of
strict evaluation for a finishing term net. Completed simulations then give
fuel thresholds paid for by interaction work. A nonevaluating term has an
infinite run, hence prefixes of every length.

Not proved here. No exact interaction-cost formula or lazy adequacy is claimed.
The infinite-run selection uses classical choice, as in `IxTreeAdequate`.
-/
import TreeCalculus.IxTreeAdequateBounds

namespace TreeCalculus.Ix.TC.Adequate

/-- Uniform partial simulation already suffices to recover a strict term value
from a finishing net, independently of syntax-depth fuel. -/
theorem term_eval_exists {m : Tm} {G : Net treeSig} {n : Nat}
    (hs : Steps eagerTable (compileTm m) n G) (hn : Normal eagerTable G) :
    ∃ v, EvalTm m v := by
  cases he : circuitFuel (n + 1) m with
  | none =>
    have hl := circuit_fuel_progress (partial_apply (n + 1)) he
      (compileTm m) (.free 0) (termNames m 0) (compileTm_wf m) (compileTm_circuit m)
    obtain ⟨j, C, hj, ht⟩ := hl
    have hb := (eager_bound (compileTm_wf m) hs hn ht).1
    omega
  | some v => exact ⟨v, circuitFuel_sound he⟩

/-- A depth-fuel threshold paid for by the sum of local application work. -/
def TermBound (m : Tm) (v : Tree) : Prop :=
  ∃ w, (∀ k, w + 1 ≤ k → termFuel k m = some v) ∧ MinPlan m v w

/-- Values cost zero interactions and one fuel unit. At application, the
positive tree-application work pays for the extra syntax-depth fuel unit. -/
theorem eval_term_bound {m : Tm} {v : Tree} (he : EvalTm m v) : TermBound m v := by
  induction he with
  | value t =>
    refine ⟨0, ?_, .value t⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | @app m n f x v _ _ ha ihm ihn =>
    obtain ⟨dm, fuelM, planM⟩ := ihm
    obtain ⟨dn, fuelN, planN⟩ := ihn
    obtain ⟨da, posA, fuelA, appA⟩ := eval_tree_bound ha
    refine ⟨dm + dn + da, ?_, .app planM planN appA⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have hf := fuelM k (by omega)
      have hx := fuelN k (by omega)
      have hv := fuelA k (by omega)
      simpa only [termFuel, hf, hx] using hv

/-- The original term-fuel exhaustion produces an exact compiled prefix. -/
theorem termFuelProgress : TermFuelProgress := by
  classical
  intro m k hfail
  by_cases he : ∃ v, EvalTm m v
  · obtain ⟨v, he⟩ := he
    obtain ⟨w, fuel, plan⟩ := eval_term_bound he
    obtain ⟨n, G, vs, hb, hs, _, _⟩ := eval_circuit_min plan
      (compileTm m) (.free 0) (termNames m 0) (compileTm_wf m) (compileTm_circuit m)
    have hk : k ≤ w := by
      by_cases hk : k ≤ w
      · exact hk
      · have hv := fuel k (by omega)
        rw [hv] at hfail
        cases hfail
    exact run_take hs (Nat.le_trans hk hb)
  · have hnf : ¬ ∃ n G, Steps eagerTable (compileTm m) n G ∧ Normal eagerTable G := by
      rintro ⟨_, _, hs, hn⟩
      exact he (term_eval_exists hs hn)
    obtain ⟨s, hzero, hstep⟩ := infinite_of_not_finishing hnf
    exact ⟨s k, hzero ▸ Ars.run_prefix s hstep k⟩

end TreeCalculus.Ix.TC.Adequate
