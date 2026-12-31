/-
# Schedule-independent compiled I application

**`i_strict`** constructs the source strict derivation of I applied to any
normal value. **`i_sound`** compiles this family to actual interaction runs
with exact count `volume x + 4`, correct readback and no leftover agents or
loops. **`i_every_run`** extends every reduction prefix to the same literal
named result and excludes infinite schedules.

The source I rule is Zya's LTC V5 design [disp],
`docs/interaction-nets/disp-ic.md` §3.1. The net implementation is independent.

Not proved here. This is one source-dispatch family. General strict soundness
and soundness of the complete K/W-free fragment remain open in these modules.
-/
import TreeCalculus.LtcNetSoundI
import TreeCalculus.LtcNetSoundNormal

namespace TreeCalculus.Ltc.Interaction

/-- Every normal value strictly evaluates to itself [disp]. -/
theorem value_strict (v : Tree) : StrictEval (valueTerm v) (valueTerm v) := by
  induction v with
  | leaf => exact .node
  | stem t ih => exact .stem .node ih
  | fork t u iht ihu => exact .fork (.stem .node iht) ihu

/-- An explicit strict source derivation for I applied to any normal value [disp]. -/
theorem i_strict (x : Tree) :
    StrictEval (.A (valueTerm iValue) (valueTerm x)) (valueTerm x) :=
  .contract (.fork (.stem .node .node) .node) (value_strict x) (.i _) (value_strict x)

/-- The raw compiled I application has a plan including its three dispatch events. -/
theorem i_plan (x : Tree) :
    Ix.Region.Plan application table (rawSyntax (.A (valueTerm iValue) (valueTerm x)))
      x (Ix.Region.volume x + 4) := by
  have hp : 0 < Ix.Region.volume x := by rw [← valueTerm_size]; exact size_pos _
  have h := Ix.Region.Plan.app (normal_plan iValue) (normal_plan x) (apply_i x)
  have he : (Ix.Region.volume iValue - 1) + (Ix.Region.volume x - 1) + 3 =
      Ix.Region.volume x + 4 := by
    simp only [iValue, Ix.Region.volume, Ix.TC.treeSize] at hp ⊢
    omega
  rw [he] at h
  exact h

/-- Strict I application compiles to its argument with exact length and no garbage. -/
theorem i_sound (x : Tree) :
    ∃ G, Ix.Steps table (compile (.A (valueTerm iValue) (valueTerm x)))
        (Ix.Region.volume x + 4) G ∧ Output G x ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth x + 1) (.free 0) = some (valueTerm x) := by
  obtain ⟨G, ns, hs, hv, hc⟩ := Ix.Region.eval_circuit_local table_wellFormed
    (i_plan x) (compile _) (.free 0) (compileNames _) (compile_wf _) (compile_circuit _)
  have ho := Ix.Region.output_of_replacement (compile_support _).2 hv hc rfl rfl
  exact ⟨G, hs, ho, output_normal ho, output_readback ho _ (by omega)⟩

/-- All schedules for this strict I family reach the same named argument net. -/
theorem i_every_run (x : Tree) :
    ∃ G, Ix.Steps table (compile (.A (valueTerm iValue) (valueTerm x)))
        (Ix.Region.volume x + 4) G ∧ Output G x ∧
      (∀ k M, Ix.Steps table (compile (.A (valueTerm iValue) (valueTerm x))) k M →
        k ≤ Ix.Region.volume x + 4 ∧ Ix.Steps table M (Ix.Region.volume x + 4 - k) G) ∧
      (∀ k H, Ix.Steps table (compile (.A (valueTerm iValue) (valueTerm x))) k H →
        Ix.Normal table H → k = Ix.Region.volume x + 4 ∧ H = G) ∧
      ¬ ∃ s : Nat → Ix.Net signature,
        s 0 = compile (.A (valueTerm iValue) (valueTerm x)) ∧
        ∀ i, Ix.Step table (s i) (s (i + 1)) := by
  obtain ⟨G, hs, ho, hn, _⟩ := i_sound x
  exact ⟨G, hs, ho, (fun _ _ h => finishing_bound (compile_wf _) hs hn h),
    (fun _ _ h hh => finishing_unique (compile_wf _) hs hn h hh),
    Ix.no_infinite_run table_wellFormed table_deterministic (compile_wf _) hs hn⟩

end TreeCalculus.Ltc.Interaction
