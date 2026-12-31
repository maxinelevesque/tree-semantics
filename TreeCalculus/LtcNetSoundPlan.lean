/-
# Compressing already evaluated values in LTC circuit plans

**`normal_plan_unique`** identifies both the result and the cost of any
plan for a compiled normal value, by actual net execution and W1 uniqueness.
**`compress_plan`** replaces normal variable compilations by atomic value
leaves in a pattern plan, subtracting precisely their constructor-building
cost. **`Pattern.savings_size`** expresses that subtraction by source size.
The source syntax is LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. Compression does not create a plan for a root contraction.
It requires a plan for the expanded pattern and a contextual dispatcher
simulation before it can be used in strict soundness.
-/
import TreeCalculus.LtcNetSoundTemplate

namespace TreeCalculus.Ltc.Interaction

/-- An arbitrary plan for a normal value has the known value and exact cost. -/
theorem normal_plan_unique (v : Tree) {w : Tree} {n : Nat}
    (h : Ix.Region.Plan application table (rawSyntax (valueTerm v)) w n) :
    w = v ∧ n = Ix.Region.volume v - 1 := by
  obtain ⟨G, ns, hs, hv, hc⟩ := Ix.Region.eval_circuit_local table_wellFormed h
    (compile (valueTerm v)) (.free 0) (compileNames (valueTerm v))
    (compile_wf _) (compile_circuit _)
  have ho := Ix.Region.output_of_replacement (compile_support _).2 hv hc rfl rfl
  obtain ⟨F, ht, hf, hn, _⟩ := normal_sound v
  obtain ⟨he, eq⟩ := finishing_unique (compile_wf _) ht hn hs (output_normal ho)
  subst G
  obtain ⟨ms, hr, _, _, _⟩ := hf
  exact ⟨hv.shape.functional hr.shape, he⟩

/-- Number of application nodes in a literal source pattern [disp]. -/
def Pattern.netApps : Pattern → Nat
  | .node | .var _ => 0
  | .app f x => Pattern.netApps f + Pattern.netApps x + 1

/-- Constructor-building events saved by substituting values as atoms. -/
def Pattern.savings (σ : Nat → Tree) : Pattern → Nat
  | .node => 0
  | .var i => Ix.Region.volume (σ i) - 1
  | .app f x => savings σ f + savings σ x

/-- Saved normal builds plus the skeleton's leaves equal literal-node size. -/
theorem Pattern.savings_size (σ : Nat → Tree) (p : Pattern) :
    Pattern.savings σ p + Pattern.netApps p + 1 = size (p.inst (fun i => valueTerm (σ i))) := by
  induction p with
  | node => rfl
  | var i =>
    have hp : 0 < Ix.Region.volume (σ i) := by
      rw [← valueTerm_size]
      exact size_pos _
    simp only [Pattern.savings, Pattern.netApps, Pattern.inst, valueTerm_size]
    omega
  | app f x ihf ihx =>
    simp only [Pattern.savings, Pattern.netApps, Pattern.inst, size]
    omega

/-- Compress a plan after evaluating all substituted variables [disp]. -/
theorem compress_plan (p : Pattern) (σ : Nat → Tree) {v : Tree} {n : Nat}
    (h : Ix.Region.Plan application table
      (rawSyntax (p.inst (fun i => valueTerm (σ i)))) v n) :
    ∃ k, Ix.Region.Plan application table (Pattern.valueSyntax σ p) v k ∧ n = k + Pattern.savings σ p := by
  induction p generalizing v n with
  | node =>
    cases h with
    | value => exact ⟨0, .value _, rfl⟩
  | var i =>
    obtain ⟨rfl, he⟩ := normal_plan_unique (σ i) h
    exact ⟨0, .value _, by simpa only [Pattern.savings, Nat.zero_add] using he⟩
  | app f x ihf ihx =>
    cases h with
    | app hf hx ha =>
      obtain ⟨kf, pf, ef⟩ := ihf hf
      obtain ⟨kx, px, ex⟩ := ihx hx
      refine ⟨_, .app pf px ha, ?_⟩
      simp only [Pattern.savings]
      omega

end TreeCalculus.Ltc.Interaction
