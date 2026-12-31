/-
# Cost inversions for lazy source-machine adequacy

**`irs14CbnForce_invC`** and **`irs14CbnFix_unfoldC`** recover strictly
cheaper source computations from forcing and recursive execution.
**`irs14EqThunk_invC`** recovers both actual code-argument forcings and the
exact equality verdict. **`irs14CbnModal_depth`** handles modal jumps, which
paste code literally and therefore need not consume an extra tree step.

Not proved here. These inversions are prerequisites for reverse source
adequacy, not a claim that the complete source equation theory is sound.
-/
import TreeCalculus.IntRecSourceMachineTyping

namespace TreeCalculus

open Tree
open Expr

/-- Forcing a delayed code/environment pair contains its cheaper code run. -/
theorem irs14CbnForce_invC {c γ r : Tree} {n : Nat}
    (h : EvalC irs14Force (.fork c γ) r n) :
    ∃ k, EvalC c γ r k ∧ k < n := by
  cases h with
  | s h1 h2 h3 =>
    cases h1.eval.det (fstT_eval c γ)
    cases h2.eval.det (sndT_eval c γ)
    exact ⟨_, h3, by have := h1.pos; have := h2.pos; omega⟩

/-- Forcing an encoded source thunk contains the source closure's own run. -/
theorem irs14CbnClosForce_invC {a : irs14CbnClos} {r : Tree} {n : Nat}
    (h : EvalC irs14Force (irs14CbnClosTree a) r n) :
    ∃ k, (match a with
      | .mk M δ γ => EvalC (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ) r k) ∧
      k < n := by
  cases a with
  | mk M δ γ => exact irs14CbnForce_invC h

/-- Exact expression costs exist for every expression evaluation. -/
theorem irs14Ev_cost {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree}
    (h : Ev ρ e r) : ∃ n, EvC ρ e r n := by
  induction h with
  | var x => exact ⟨0, .var x⟩
  | const t => exact ⟨0, .const t⟩
  | app h1 h2 h3 ih1 ih2 =>
    obtain ⟨n1, hn1⟩ := ih1
    obtain ⟨n2, hn2⟩ := ih2
    obtain ⟨n3, hn3⟩ := h3.cost
    exact ⟨_, .app hn1 hn2 hn3⟩

/-- Bracket abstraction has positive overhead even when a variable is unused. -/
theorem irs14Overhead_pos {V : Type} (e : Expr (Option V)) : 0 < overhead e := by
  induction e with
  | var x => cases x <;> simp [overhead]
  | const t => simp [overhead]
  | app e f ihe ihf => simp only [overhead]; omega

/-- Recover an actual costed expression body from a costed closure call. -/
theorem irs14Lam_invC {V : Type} {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree} {n : Nat}
    (h : EvalC (lam ρ e) v r n) :
    ∃ k, EvC (ext ρ v) e r k ∧ k < n := by
  obtain ⟨k, hk⟩ := irs14Ev_cost (lam_spec_conv h.eval)
  have he := (h.det (lam_cost hk)).2
  exact ⟨k, hk, by have := irs14Overhead_pos e; omega⟩

/-- Both strict code-primitive observations are present at smaller actual cost. -/
theorem irs14EqThunk_invC {a b r : Tree} {n : Nat}
    (h : EvalC (lam (ext ρ0 a) irs14EqThunkBody) b r n) :
    ∃ c d k l, EvalC irs14Force a c k ∧ EvalC irs14Force b d l ∧
      k < n ∧ l < n ∧ r = (if c = d then tt else ff) := by
  classical
  obtain ⟨j, hj, hjn⟩ := irs14Lam_invC h
  change EvC _ (.app (.app (.const eqT) (.app (.const irs14Force) (.var (some none))))
    (.app (.const irs14Force) (.var none))) r j at hj
  cases hj with
  | app hf hb heq =>
    cases hf with
    | app hEq ha hp =>
      cases hEq
      cases ha with
      | app hForce hVar hA =>
        cases hForce; cases hVar
        cases hb with
        | app hForce hVar hB =>
          cases hForce; cases hVar
          obtain ⟨p, hP, hspec⟩ := eqT_spec _
          cases hp.eval.det hP
          refine ⟨_, _, _, _, hA, hB, by omega, by omega, ?_⟩
          split
          · next he => exact heq.eval.det ((hspec _).1 he)
          · next he => exact heq.eval.det ((hspec _).2 he)

/-- The recursive source body is cheaper than the recursive tree run. -/
theorem irs14CbnFix_unfoldC {δ : Nat → Tree} {A : IrcTy} {M : IrcTm} {γ r : Tree} {n : Nat}
    (h : EvalC (irs14CbnC δ (.fix A M)) γ r n) :
    ∃ k, EvalC (irs14CbnC δ M)
      (.fork .leaf (.fork (.fork .leaf (irs14CbnC δ (.fix A M))) .leaf)) r k ∧ k < n := by
  rw [irs14Cbn_fix_code] at h ⊢
  obtain ⟨f, k, hf, hk, hkn⟩ := fixT_unfold h
  cases hf.det (ircFixFT_eval _ _)
  cases hk with
  | s h1 h2 h3 =>
    cases h1; cases h2
    cases h3 with
    | s g1 g2 g3 =>
      cases g1
      cases g2.eval.det (irs14DelayEnv_eval _)
      exact ⟨_, g3, by omega⟩

mutual
def irs14CbnCodeDepth : irs14CbnCode → Nat
  | .mk _ δ => irs14CbnModDepth δ
def irs14CbnModDepth : irs14CbnModEnv → Nat
  | .nil => 0
  | .cons c δ => max (irs14CbnCodeDepth c + 1) (irs14CbnModDepth δ)
end

/-- Modal lookup descends the finite code-environment structure. -/
theorem irs14CbnModal_depth : ∀ {δ : irs14CbnModEnv} {i : Nat} {M : IrcTm} {δ' : irs14CbnModEnv},
    irs14CbnCodeAt δ i = some (.mk M δ') → irs14CbnModDepth δ' < irs14CbnModDepth δ
  | .nil, _, _, _, h => by cases h
  | .cons c δ, 0, M, δ', h => by
    cases h
    have := Nat.le_max_left (irs14CbnCodeDepth (.mk M δ') + 1) (irs14CbnModDepth δ)
    change irs14CbnModDepth δ' < max (irs14CbnModDepth δ' + 1) (irs14CbnModDepth δ)
    change irs14CbnModDepth δ' + 1 ≤ _ at this
    omega
  | .cons c δ, i + 1, M, δ', h => by
    have hlt := irs14CbnModal_depth (δ := δ) h
    exact Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)

end TreeCalculus
