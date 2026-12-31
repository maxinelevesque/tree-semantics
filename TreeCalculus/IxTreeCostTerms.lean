/-
# Exact costs for closed terms in arbitrary local circuits

**`EvalTmN`** adds the costs of strict subterm evaluation and `EvalNet`
application. **`EvalTmN.sound`** and **`EvalTmN.every_finishing_run`** fix the
standalone cost. **`context_eq_standalone`** executes a local term circuit
in exactly the length of any standalone finishing run, at any names and
attachment, without a step-renaming assumption.

Not proved here. An arbitrary larger net may also take unrelated steps;
those are not part of the isolated local evaluation phase asserted here.
-/
import TreeCalculus.IxTreeCost

namespace TreeCalculus.Ix.TC.Cost

/-- Strict closed-term evaluation with the sum of all application costs. -/
inductive EvalTmN : Tm → Tree → Nat → Prop where
  | value (v : Tree) : EvalTmN (.value v) v 0
  | app {m l f x v nf nx na} : EvalTmN m f nf → EvalTmN l x nx → EvalNet f x v na →
      EvalTmN (.app m l) v (nf + nx + na)

/-- Every strict closed-term evaluation has the recursively specified cost. -/
theorem evalTm_has_cost {m : Tm} {v : Tree} (h : EvalTm m v) : ∃ n, EvalTmN m v n := by
  induction h with
  | value v => exact ⟨_, .value v⟩
  | app _ _ he ihm ihn =>
    obtain ⟨_, hm⟩ := ihm
    obtain ⟨_, hn⟩ := ihn
    obtain ⟨_, ha⟩ := eval_has_cost he
    exact ⟨_, .app hm hn ha⟩

/-- Indexed term evaluation supplies an indexed local execution plan. -/
theorem EvalTmN.plan {m : Tm} {v : Tree} {n : Nat} (h : EvalTmN m v n) :
    EvalPlanN m v n := by
  induction h with
  | value v => exact .value v
  | app _ _ he ihm ihn => exact .app ihm ihn he.applyAtN

/-- Indexed term evaluation forgets to the existing strict semantics. -/
theorem EvalTmN.eval {m : Tm} {v : Tree} {n : Nat} (h : EvalTmN m v n) : EvalTm m v := by
  induction h with
  | value v => exact .value v
  | app _ _ he ihm ihn => exact .app ihm ihn he.eval

/-- Standalone compilation realizes the explicit closed-term cost. -/
theorem EvalTmN.sound {m : Tm} {v : Tree} {n : Nat} (h : EvalTmN m v n) :
    ∃ G, Steps eagerTable (compileTm m) n G ∧ Output G v := by
  obtain ⟨G, vs, hs, hr, hc⟩ := eval_circuit_local_n h.plan (compileTm m) (.free 0)
    (termNames m 0) (compileTm_wf m) (compileTm_circuit m)
  exact ⟨G, hs, output_of_exact_replacement (baseStore_support m.code.kinds 0) hr hc rfl⟩

/-- Every standalone finishing run has the explicit closed-term cost. -/
theorem EvalTmN.every_finishing_run {m : Tm} {v : Tree} {n : Nat} (h : EvalTmN m v n)
    {k : Nat} {G : Net treeSig} (hs : Steps eagerTable (compileTm m) k G)
    (hn : Normal eagerTable G) : k = n := by
  obtain ⟨H, ht, ho⟩ := h.sound
  exact (eager_unique (compileTm_wf m) ht (output_normal ho) hs hn).1

/-- A local circuit executes in exactly any standalone finishing run's length. -/
theorem context_eq_standalone {m : Tm} {v : Tree} (he : EvalTm m v)
    {k : Nat} {H : Net treeSig} (hs : Steps eagerTable (compileTm m) k H)
    (hn : Normal eagerTable H) (N : Net treeSig) (q : Port) (ns : List Name)
    (hw : WF N) (hr : Circuit N q m ns) :
    ∃ G vs, Steps eagerTable N k G ∧ Region G q v vs ∧ LocalChange N G ns vs := by
  obtain ⟨n, hc⟩ := evalTm_has_cost he
  have hk := hc.every_finishing_run hs hn
  subst k
  exact eval_circuit_local_n hc.plan N q ns hw hr

/-- Universally valid indexed local application certificates have one common count. -/
theorem applyAtN_count_unique {f x v w : Tree} {n k : Nat}
    (h : ApplyAtN f x v n) (g : ApplyAtN f x w k) : n = k := by
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  obtain ⟨G, vs, hs, hr, hc⟩ := h (compile f x) (.base 0) _ _ (.free 0)
    (compile_wf f x) (compile_application f x) hf hx hn (compile_result_wire f x)
    (by intro c _; simp [Port.owner])
  obtain ⟨H, ws, ht, htreg, htchg⟩ := g (compile f x) (.base 0) _ _ (.free 0)
    (compile_wf f x) (compile_application f x) hf hx hn (compile_result_wire f x)
    (by intro c _; simp [Port.owner])
  have ho := output_of_exact_replacement (compile_agents f x) hr hc rfl
  have hp := output_of_exact_replacement (compile_agents f x) htreg htchg rfl
  exact (eager_unique (compile_wf f x) ht (output_normal hp) hs (output_normal ho)).1

end TreeCalculus.Ix.TC.Cost
