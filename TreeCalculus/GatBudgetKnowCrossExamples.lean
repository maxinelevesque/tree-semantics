/-
# Distinct schemes, private evidence, and priced exchange

Agent `false` has only atomic axiom 0; agent `true` has only atomic axiom 1.
They use the indexed calculus of `GatBudgetKnowCross`. These are different
axiom schemes, with different bounded theorem sets: **`gbxDifferent`** proves
that only the first knows atom 0 at budget 2 and only the second knows atom 1
at budget 3. **`gbxExchange`** constructs object certificates for the
conjunction of both facts at budgets 21 and 17 respectively, using quotation
of the other scheme's proof followed by priced cross-reflection.
Universal `gbxTransfer` makes the full systems' unbounded theorem sets
coincide. The distinction proved here concerns their axiom schemes and
their bounded theorem sets, not permanent deductive incomparability.

**`gbxCheckpoint`** records the resulting true, finitely known checkpoint.
Both agents know it at their respective budgets, and its truth is equivalent
to everyone knowing it. This equivalence is a consequence of the constructed
evidence exchange; it is not a diagonal sentence that supports itself.
Barwise (TARK 1988 [Rec]) and Artemov (TCS 2006 [Rec]) distinguish fixed-point
from iterate common knowledge. This already-established checkpoint is only
a basic finite example of an inhabited fixed-point equation, and is not
claimed to supply their common-knowledge constructions.

Not proved here. A heterogeneous self-supporting Henkin fixed point or
FairBot theorem remains open. The checkpoint does not close that gap, nor
the problem of adding a separate base fact to that Henkin construction.
No greatest fixed point, iterate common knowledge, or compilation to tree
certificates/search is asserted. The explicit small budgets belong to this
new weighted syntax calculus, not to the older `gpwPrv` checker.
-/
import TreeCalculus.GatBudgetKnowCross

namespace TreeCalculus
namespace Gat

theorem gbxSize_pos (φ : gbxFm) : 1 ≤ gbxSize φ := by
  cases φ <;> simp only [gbxSize] <;> omega

theorem gbxCost_pos (p : gbxCert) : 2 ≤ gbxCost p := by
  induction p with
  | base n => simp only [gbxCost]; omega
  | ak φ ψ =>
    have := gbxSize_pos φ
    have := gbxSize_pos ψ
    simp only [gbxCost, gbxSize]
    omega
  | ass φ ψ χ =>
    have := gbxSize_pos φ
    have := gbxSize_pos ψ
    have := gbxSize_pos χ
    simp only [gbxCost, gbxSize]
    omega
  | mp p q ihp ihq => simp only [gbxCost]; omega
  | pair p q ihp ihq => simp only [gbxCost]; omega
  | left p ih => simp only [gbxCost]; omega
  | right p ih => simp only [gbxCost]; omega
  | quote j k p ih => simp only [gbxCost]; omega
  | refl j k φ => have := gbxSize_pos φ; simp only [gbxCost]; omega

/-- Below 5 the only accepted conclusions are the agent's own atomic axioms. -/
theorem gbxSmall (A : Bool → Nat → Bool) : ∀ (p : gbxCert) (i : Bool) (φ : gbxFm),
    gbxCheck A i p = some φ → gbxCost p ≤ 4 →
    ∃ n, A i n = true ∧ φ = .atom n ∧ n + 2 ≤ 4 := by
  intro p
  induction p with
  | base n =>
    intro i φ hp hc
    by_cases ha : A i n = true
    · simp only [gbxCheck, ha, ↓reduceIte, Option.some.injEq] at hp
      exact ⟨n, ha, hp.symm, hc⟩
    · simp [gbxCheck, ha] at hp
  | ak α β =>
    intro i φ hp hc
    have := gbxSize_pos α
    have := gbxSize_pos β
    simp only [gbxCost, gbxSize] at hc
    omega
  | ass α β γ =>
    intro i φ hp hc
    have := gbxSize_pos α
    have := gbxSize_pos β
    have := gbxSize_pos γ
    simp only [gbxCost, gbxSize] at hc
    omega
  | mp p q _ _ =>
    intro i φ hp hc
    have := gbxCost_pos p
    have := gbxCost_pos q
    simp only [gbxCost] at hc
    omega
  | pair p q _ _ =>
    intro i φ hp hc
    have := gbxCost_pos p
    have := gbxCost_pos q
    simp only [gbxCost] at hc
    omega
  | left p ih =>
    intro i φ hp hc
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      obtain ⟨n, _, hα, _⟩ := ih i α he (by simp only [gbxCost] at hc; omega)
      subst α
      simp [gbxCheck, he] at hp
  | right p ih =>
    intro i φ hp hc
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      obtain ⟨n, _, hα, _⟩ := ih i α he (by simp only [gbxCost] at hc; omega)
      subst α
      simp [gbxCheck, he] at hp
  | quote j k p ih =>
    intro i φ hp hc
    cases he : gbxCheck A j p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      by_cases hk : gbxCost p ≤ k
      · have := gbxCost_pos p
        simp only [gbxCost] at hc
        omega
      · simp [gbxCheck, he, hk] at hp
  | refl j k α =>
    intro i φ hp hc
    have := gbxSize_pos α
    simp only [gbxCost] at hc
    omega

/-- Two genuinely different decidable schemes, rather than two names for one. -/
def gbxAgents (i : Bool) (n : Nat) : Bool :=
  if i then decide (n = 1) else decide (n = 0)

theorem gbxAtom0 : gbxPrv gbxAgents false 2 (.atom 0) :=
  ⟨.base 0, rfl, Nat.le_refl _⟩

theorem gbxAtom1 : gbxPrv gbxAgents true 3 (.atom 1) :=
  ⟨.base 1, rfl, Nat.le_refl _⟩

/-- **The bounded theorem sets differ in both directions.** -/
theorem gbxDifferent :
    gbxPrv gbxAgents false 2 (.atom 0) ∧ ¬ gbxPrv gbxAgents true 2 (.atom 0) ∧
    gbxPrv gbxAgents true 3 (.atom 1) ∧ ¬ gbxPrv gbxAgents false 3 (.atom 1) := by
  refine ⟨gbxAtom0, ?_, gbxAtom1, ?_⟩
  · rintro ⟨p, hp, hc⟩
    obtain ⟨n, ha, hn, _⟩ := gbxSmall gbxAgents p true (.atom 0) hp (by omega)
    simp only [gbxFm.atom.injEq] at hn
    subst n
    simp [gbxAgents] at ha
  · rintro ⟨p, hp, hc⟩
    obtain ⟨n, ha, hn, _⟩ := gbxSmall gbxAgents p false (.atom 1) hp (by omega)
    simp only [gbxFm.atom.injEq] at hn
    subst n
    simp [gbxAgents] at ha

theorem gbxPair {A : Bool → Nat → Bool} {i : Bool} {a b : Nat} {φ ψ : gbxFm} :
    gbxPrv A i a φ → gbxPrv A i b ψ → gbxPrv A i (a + b + 1) (.cnj φ ψ) := by
  rintro ⟨p, hp, hc⟩ ⟨q, hq, hd⟩
  exact ⟨.pair p q, by simp [gbxCheck, hp, hq], by simp only [gbxCost]; omega⟩

/-- The fact assembled from evidence private to the two schemes initially. -/
def gbxJoint : gbxFm := .cnj (.atom 0) (.atom 1)

/-- Distinct budgets suffice for the actual exchange certificates. -/
def gbxProfile (i : Bool) : Nat := if i then 17 else 21

/-- **Both agents derive the joint fact by priced cross-reflection.** -/
theorem gbxExchange : ∀ i, gbxPrv gbxAgents i (gbxProfile i) gbxJoint := by
  intro i
  cases i
  · have h : gbxPrv gbxAgents false 18 (.atom 1) := gbxTransfer false gbxAtom1
    exact gbxPair gbxAtom0 h
  · have h : gbxPrv gbxAgents true 13 (.atom 0) := gbxTransfer true gbxAtom0
    exact gbxPair h gbxAtom1

/-- A nonvacuous valuation supporting precisely the two initial facts. -/
def gbxVal (n : Nat) : Prop := n = 0 ∨ n = 1

theorem gbxVal_sound (i : Bool) (n : Nat) (h : gbxAgents i n = true) : gbxVal n := by
  cases i <;> simp [gbxAgents] at h
  · exact Or.inl h
  · exact Or.inr h

/-- **A finitely known checkpoint**, established by evidence exchange, not diagonalization. -/
theorem gbxCheckpoint :
    (∀ i, gbxPrv gbxAgents i (gbxProfile i) gbxJoint) ∧
    gbxTrue gbxAgents gbxVal gbxJoint ∧
    (gbxTrue gbxAgents gbxVal gbxJoint ↔
      ∀ i, gbxPrv gbxAgents i (gbxProfile i) gbxJoint) := by
  have ht := gbxSound gbxVal_sound (gbxExchange false)
  exact ⟨gbxExchange, ht, ⟨fun _ => gbxExchange, fun _ => ht⟩⟩

end Gat
end TreeCalculus
