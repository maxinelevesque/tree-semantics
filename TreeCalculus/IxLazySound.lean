/-
# Strict soundness for one demanded root suspension

**`demand_sound`** proves that `Tree.Eval f x v` gives a finishing run of
`compileDemand f x`, with actual readback v and no other agents or scalar
loops. **`demand_every_run`** bounds every finite prefix, extends it to the
same literal named result, identifies every finishing length and result,
and excludes infinite runs. Only the input application is suspended; f and
x are tree values, and subsequent S branches use the frozen eager rules.
The D/E demand driver pays for both copying and erasing the evaluated result.

The proof reuses eager context-general application and counit simulations
after one actual D/P forcing step. W3's `discarded_divergence` remains the
contrast: strict expression evaluation need not exist for every finishing
lazy program. No completeness assertion is inferred from strict soundness.

Not proved here. Soundness of arbitrary nested suspended compilation or of
the N-driven compiler is open. A table whose S rule suspends both branches,
its call-by-need soundness, and at-most-once forcing for that table are not
established by these root-suspension results.
-/
import TreeCalculus.IxLazyOpen
import TreeCalculus.IxLazyOutput
import TreeCalculus.IxTreeEager
import TreeCalculus.IxTreeComonoidCounit

namespace TreeCalculus.Ix.Lazy

/-- The eager phase after opening P evaluates and discharges the D/E driver. -/
theorem Demand.finish {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps TC.eagerTable (Demand.opened f x) n G ∧ TC.Output G v := by
  have h := Demand.opened_spec f x
  have hw := Demand.opened_wf f x
  have dn : Demand.duplicator ∉
      Demand.application :: (Demand.functionNames f ++ Demand.argumentNames f x) := by
    simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, h.function.shape.consumer_not_mem h.duplicate_kind rfl,
      h.argument.shape.consumer_not_mem h.duplicate_kind rfl⟩
  have en : Name.base 1 ∉
      Demand.application :: (Demand.functionNames f ++ Demand.argumentNames f x) := by
    simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, h.function.shape.consumer_not_mem h.erase_kind rfl,
      h.argument.shape.consumer_not_mem h.erase_kind rfl⟩
  obtain ⟨n, C, vs, hs, hv, hc⟩ := TC.eval_apply_local he (Demand.opened f x)
    Demand.application (Demand.functionNames f) (Demand.argumentNames f x)
    (.principal Demand.duplicator) hw h.apply_kind h.function h.argument h.distinct h.result
    (by intro c hm heq; exact dn ((Option.some.inj heq) ▸ hm))
  have dC := hc.preserve_agent h.duplicate_kind dn
  have eC := hc.preserve_agent h.erase_kind en
  have awayD (j : Nat) : ∀ c ∈ Demand.application ::
      (Demand.functionNames f ++ Demand.argumentNames f x),
      (Port.auxiliary Demand.duplicator j).owner ≠ some c := by
    intro c hm heq
    exact dn ((Option.some.inj heq) ▸ hm)
  have spare := hc.wires _ _ h.spare
    (by intro c hm heq; exact en ((Option.some.inj heq) ▸ hm)) (awayD 1)
  have output := hc.wires _ _ h.output (by intro c _; simp [Port.owner]) (awayD 0)
  have ev : Name.base 1 ∉ vs := hv.shape.consumer_not_mem eC rfl
  obtain ⟨G, ws, htail, hvalue, hchange⟩ := TC.Comonoid.counit C Demand.duplicator
    (.base 1) v vs (.free 0) true (hs.wf TC.eagerTable_wellFormed hw) dC eC hv
    (List.nodup_cons.mpr ⟨hv.shape.consumer_not_mem dC rfl, hv.distinct⟩)
    (by decide) (by decide) spare output (by
      intro c hm
      refine ⟨?_, by simp [Port.owner]⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · decide
      · intro heq
        exact ev ((Option.some.inj heq) ▸ hm)) (by decide)
  have kept := hc.keep (kept := [.base 1, Demand.duplicator]) (by
    intro c hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [eC]; rfl
    · rw [dC]; rfl)
  have middle : TC.LocalChange (Demand.opened f x) C
      (.base 1 :: Demand.duplicator :: Demand.application ::
        (Demand.functionNames f ++ Demand.argumentNames f x))
      (.base 1 :: Demand.duplicator :: vs) := by
    apply kept.congr <;> intro c <;>
      simp [List.mem_append, or_comm, or_left_comm, or_assoc]
  have allChange := (h.change.trans middle (Demand.surrogate_wf f x)).trans hchange
    (Demand.surrogate_wf f x)
  have ho := TC.output_of_exact_replacement (Demand.support f x) hvalue allChange rfl
  exact ⟨n + 2 * v.size, G, hs.trans htail, ho⟩

/-- Strict tree application is sound for the explicitly root-suspended compiler. -/
theorem demand_sound {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps lazyTable (compileDemand f x) n G ∧ Normal lazyTable G ∧
      Output G v ∧ readback G (TC.treeDepth v + 1) (.free 0) = some v := by
  obtain ⟨n, G, hs, ho⟩ := Demand.finish he
  have hout := output_of_eager ho
  exact ⟨n + 1, eagerEmbedding.toMorphism.net G,
    by simpa [Nat.add_comm] using Ars.Run.step (Demand.open_step f x) (eager_steps hs),
    output_normal hout, hout, output_readback hout _ (by omega)⟩

/-- Every order finishes at the same no-garbage value, with one common budget. -/
theorem demand_every_run {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps lazyTable (compileDemand f x) n G ∧ Output G v ∧
      (∀ k C, Steps lazyTable (compileDemand f x) k C →
        k ≤ n ∧ Steps lazyTable C (n - k) G) ∧
      (∀ k H, Steps lazyTable (compileDemand f x) k H →
        Normal lazyTable H → k = n ∧ H = G) ∧
      ¬ ∃ s : Nat → Net lazySig, s 0 = compileDemand f x ∧
        ∀ i, Step lazyTable (s i) (s (i + 1)) := by
  obtain ⟨n, G, hs, hn, ho, _⟩ := demand_sound he
  have hw := compileDemand_wf f x
  exact ⟨n, G, hs, ho,
    (fun _ _ hr => Steps.bound lazyTable_wellFormed lazyTable_deterministic hw hs hn hr),
    (fun _ _ hr hnormal => Steps.unique lazyTable_wellFormed lazyTable_deterministic
      hw hs hn hr hnormal),
    Ix.no_infinite_run lazyTable_wellFormed lazyTable_deterministic hw hs hn⟩

end TreeCalculus.Ix.Lazy
