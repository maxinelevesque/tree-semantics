/-
# Eager simulation of closed application terms

**`compileTm_circuit`** places every compiled closed term in the local circuit
representation. **`eagerTm_sound`** simulates `EvalTm` with a finishing run,
correct readback, exact constructor-region support, and zero loops.
**`eagerTm_every_run`** gives the same named result and total length for every
reduction order, together with the exclusion of infinite runs.

Not proved here. Adequacy and normalization beyond the strict `EvalTm`
semantics remain separate. No closed formula for the interaction count is given.
-/
import TreeCalculus.IxTreeEager

namespace TreeCalculus.Ix.TC

/-- Preorder names of every cell in a compiled closed term. -/
def termNames (m : Tm) (i : Nat) : List Name :=
  (List.range' i m.code.kinds.length).map Name.base

/-- The compiled circuit exists inside any store and wiring containing its
finite presentation, at any offset and attachment. -/
theorem term_circuitShape (m : Tm) (i : Nat) (q : Port) (N : Net treeSig)
    (hs : ∀ a k, baseStore m.code.kinds i a = some k → N.agents a = some k)
    (hw : ∀ p r, (p, r) ∈ m.code.links i q → N.wire p = some r) :
    CircuitShape N q m (termNames m i) := by
  induction m generalizing i q with
  | value t =>
    exact .value (ofTree_regionShape t i q N hs hw)
  | app m n ihm ihn =>
    have hq := hw q (.auxiliary (.base i) 1) (by simp [Tm.code, Code.links])
    have hk := hs (.base i) .A (by simp [Tm.code, Code.kinds, baseStore])
    have left := ihm (i + 1) (.principal (.base i))
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_left ha)))
      (by
        intro p r hpr
        apply hw p r
        simp only [Tm.code, Code.links, List.mem_cons, List.mem_append]
        exact .inr (.inl hpr))
    have right := ihn (i + 1 + m.code.kinds.length) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (baseStore_cons_tail (baseStore_append_right ha)))
      (by
        intro p r hpr
        apply hw p r
        simp only [Tm.code, Code.links, List.mem_cons, List.mem_append]
        exact .inr (.inr hpr))
    have shape := CircuitShape.app hq hk left right
    simpa only [termNames, Tm.code, Code.kinds, List.length_cons, List.length_append,
      List.range'_succ, List.map_cons, List.range'_append_1, ← List.map_append] using shape

/-- A closed term compiles to a linear application circuit with external free output. -/
theorem compileTm_circuit (m : Tm) :
    Circuit (compileTm m) (.free 0) m (termNames m 0) := by
  refine ⟨term_circuitShape m 0 (.free 0) (compileTm m) (fun _ _ h => h) ?_, ?_, ?_⟩
  · intro p r hpr
    exact Code.net_edge m.code hpr
  · exact List.Pairwise.map Name.base (fun _ _ hn he => hn (Name.base.inj he)) List.nodup_range'
  · intro c _; simp [Port.owner]

/-- Strict closed-term evaluation supplies a complete local circuit plan. -/
theorem EvalTm.plan {m : Tm} {v : Tree} (h : EvalTm m v) : EvalPlan m v := by
  induction h with
  | value t => exact .value t
  | app _ _ he ihm ihn => exact .app ihm ihn (eval_apply_local he)

/-- A closed strict evaluation finishes with no scalar or agent garbage. -/
theorem eagerTm_sound {m : Tm} {v : Tree} (he : EvalTm m v) :
    ∃ n G, Steps eagerTable (compileTm m) n G ∧ Normal eagerTable G ∧
      Output G v ∧ readback G (treeDepth v + 1) (.free 0) = some v := by
  obtain ⟨n, G, vs, hs, hr, hc⟩ := eval_circuit_local he.plan (compileTm m) (.free 0)
    (termNames m 0) (compileTm_wf m) (compileTm_circuit m)
  have ho := output_of_exact_replacement (baseStore_support m.code.kinds 0) hr hc rfl
  exact ⟨n, G, hs, output_normal ho, ho, output_readback ho _ (by omega)⟩

/-- Every reduction order on a strictly evaluating closed term has the same
finishing result and total interaction count. -/
theorem eagerTm_every_run {m : Tm} {v : Tree} (he : EvalTm m v) :
    ∃ n G, Steps eagerTable (compileTm m) n G ∧ Output G v ∧
      (∀ k C, Steps eagerTable (compileTm m) k C →
        k ≤ n ∧ Steps eagerTable C (n - k) G) ∧
      (∀ k H, Steps eagerTable (compileTm m) k H → Normal eagerTable H → k = n ∧ H = G) ∧
      ¬ ∃ s : Nat → Net treeSig, s 0 = compileTm m ∧
        ∀ i, Step eagerTable (s i) (s (i + 1)) := by
  obtain ⟨n, G, hs, hn, ho, _⟩ := eagerTm_sound he
  exact ⟨n, G, hs, ho,
    (fun _ _ hr => eager_bound (compileTm_wf m) hs hn hr),
    (fun _ _ hr hnormal => eager_unique (compileTm_wf m) hs hn hr hnormal),
    eager_no_infinite_run (compileTm_wf m) hs hn⟩

end TreeCalculus.Ix.TC
