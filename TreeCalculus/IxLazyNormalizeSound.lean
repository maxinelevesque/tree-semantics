/-
# Single-output compiler soundness at arbitrary suspension depth

**`Need.nested_spine_sound`** compiles every stored application of a spine
as P, uses the new N/A dispatcher plane, and finishes with exactly its strict
value, correct readback, and no other agents or loops. The exact length is
2*apps + size(value). **`Need.nested_spine_every_run`** proves the full
schedule-independent prefix, finishing-run, and no-infinite-run consequences.

Not proved here. This theorem covers the explicitly defined infinite spine
fragment. General `Need.compile f x` soundness, recursive S/triage, and lazy
completeness remain open. The S comparison modules prove a concrete program,
not those general simulation obligations.
-/
import TreeCalculus.IxLazyNormalize

namespace TreeCalculus.Ix.Lazy

/-- The strict semantics of a spine has exactly the structurally computed value. -/
theorem Spine.eval_unique {s : Spine} {v : Tree} (h : TC.EvalTm s.term v) : v = s.value := by
  induction s generalizing v with
  | leaf => cases h; rfl
  | stem s ih =>
    cases h with
    | app hf hx he =>
      cases hf
      exact (Tree.Eval.det he (.leaf _)).trans (congrArg Tree.stem (ih hx))
  | app s ih =>
    cases h with
    | app hf hx he =>
      cases hf
      exact (Tree.Eval.det he (.leaf _)).trans (congrArg Tree.stem (ih hx))

/-- Every nested suspension in the one-output compiler is certified syntax. -/
theorem driveSyntax_region (s : Syntax) :
    Region (driveSyntax s) (.principal (.base 0)) s (s.names 1) := by
  have linear : (wireEnds ((.free 0, .auxiliary (.base 0) 0) ::
      s.links 1 (.principal (.base 0)))).Nodup := by
    apply (driveSyntax_ports s).nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, TC.basePorts_nodup _ _⟩
    intro hm
    obtain ⟨i, hi, _, _⟩ := TC.basePorts_owner hm
    cases hi
  have shape := syntax_region s 1 (.principal (.base 0)) (driveSyntax s)
    (fun a k ha => syntaxStore_cons_tail ha) (by
      intro p q hpq
      exact TC.wireOf_edge linear (List.mem_cons_of_mem _ hpq))
  apply shape.at_sink _ (show (driveSyntax s).agents (.base 0) = some .N from rfl) rfl rfl
  exact List.Pairwise.map Name.base (fun _ _ hn he => hn (Name.base.inj he)) List.nodup_range'

namespace Need

/-- Correct single-output need compilation of arbitrarily nested spines. -/
theorem nested_spine_sound (s : Spine) :
    ∃ G, Steps needTable (compileSyntax s.syntax) (2 * s.apps + s.value.size) G ∧
      Output G s.value ∧ Normal needTable G ∧
      readback G (TC.treeDepth s.value + 1) (.free 0) = some s.value := by
  have hr := driveSyntax_region s.syntax
  have hn : (driveSyntax s.syntax).agents (.base 0) = some .N := rfl
  obtain ⟨G, vs, hs, hv, hc⟩ := normalize_spine s (driveSyntax s.syntax) (.base 0)
    (s.syntax.names 1) (.free 0) (driveSyntax_wf s.syntax) hn hr
    (List.nodup_cons.mpr ⟨hr.shape.consumer_not_mem hn rfl, hr.distinct⟩)
    rfl (by intro a _; simp [Port.owner])
  have out : Lazy.Output G s.value := by
    refine ⟨vs, hv, ?_, hc.loops⟩
    intro a
    constructor
    · intro hp
      by_cases hm : a ∈ vs
      · exact hm
      · exfalso
        by_cases hb : a ∈ .base 0 :: s.syntax.names 1
        · rw [hc.removed a hb hm] at hp
          cases hp
        · rw [hc.agents a hb hm] at hp
          exact hb ((driveSyntax_support s.syntax a).mp hp)
    · exact hc.present a
  have hout : Output (dispatchTranslation.net G) s.value := by
    change Lazy.Output (forget.net (dispatchTranslation.net G)) s.value
    rw [forget_dispatch_net]
    exact out
  exact ⟨dispatchTranslation.net G,
    dispatchEmbedding.steps_map (fun _ hr => normTable_need hr) hs,
    hout, output_normal hout, Lazy.output_readback hout _ (by omega)⟩

/-- Soundness phrased directly against the repository's strict closed-term
semantics, for the explicitly delimited nested-suspension fragment. -/
theorem nested_spine_eval_sound {s : Spine} {v : Tree} (he : TC.EvalTm s.term v) :
    ∃ G, Steps needTable (compileSyntax s.syntax) (2 * s.apps + s.value.size) G ∧
      Output G v ∧ Normal needTable G ∧
      readback G (TC.treeDepth v + 1) (.free 0) = some v := by
  have eq := Spine.eval_unique he
  subst v
  exact nested_spine_sound s

/-- Every prefix extends to the same literal, garbage-free value net. -/
theorem nested_spine_every_run (s : Spine) :
    ∃ G, Steps needTable (compileSyntax s.syntax) (2 * s.apps + s.value.size) G ∧ Output G s.value ∧
      (∀ k C, Steps needTable (compileSyntax s.syntax) k C →
        k ≤ 2 * s.apps + s.value.size ∧
          Steps needTable C (2 * s.apps + s.value.size - k) G) ∧
      (∀ k H, Steps needTable (compileSyntax s.syntax) k H → Normal needTable H →
        k = 2 * s.apps + s.value.size ∧ H = G) ∧
      ¬ ∃ f : Nat → Net needSig, f 0 = compileSyntax s.syntax ∧
        ∀ i, Step needTable (f i) (f (i + 1)) := by
  obtain ⟨G, hs, ho, hn, _⟩ := nested_spine_sound s
  have hw := compileSyntax_wf s.syntax
  exact ⟨G, hs, ho,
    fun _ _ hr => Steps.bound needTable_wellFormed needTable_deterministic hw hs hn hr,
    fun _ _ hr hnormal => Steps.unique needTable_wellFormed needTable_deterministic hw hs hn hr hnormal,
    Ix.no_infinite_run needTable_wellFormed needTable_deterministic hw hs hn⟩

end Need

end TreeCalculus.Ix.Lazy
