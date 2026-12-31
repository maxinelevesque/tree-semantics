/-
# Private facts require reflection, not merely foreign proof quotation

In the concrete distinct schemes of `GatBudgetKnowCrossExamples`, each
agent's private atom can be transferred by an actual priced reflection
certificate. **`gbxReflectionNecessary`** proves that every certificate of
the foreign atom must use reflection in the reader's own derivation. This
holds at every budget, even
when quotation may embed and check arbitrary foreign certificates.

The proof uses **`gbxFreeSound`**, an auxiliary propositional interpretation
that treats every box as true. All rules other than reflection preserve this
interpretation under the reader's own atomic axioms; foreign quoted proofs
may themselves use reflection without restriction. It is not the intended
box semantics: it is a separating interpretation for the fragment with no
reflection, used solely for nonderivability. Thus the two source theories
are genuinely different before the extra cross-reflection principle is
used; changing an index label alone does not explain the exchange theorem.

Not proved here. This is not a reflection lower bound as a function of the
grade, nor a heterogeneous diagonal or FairBot result. The checker and
certificates remain Lean datatypes rather than compiled tree programs.
-/
import TreeCalculus.GatBudgetKnowCrossExamples

namespace TreeCalculus
namespace Gat

/-- No reflection in the active derivation; embedded foreign proofs are unrestricted. -/
def gbxFree : gbxCert → Prop
  | .base _ => True
  | .ak _ _ => True
  | .ass _ _ _ => True
  | .mp p q => gbxFree p ∧ gbxFree q
  | .pair p q => gbxFree p ∧ gbxFree q
  | .left p => gbxFree p
  | .right p => gbxFree p
  | .quote _ _ _ => True
  | .refl _ _ _ => False

/-- A separating interpretation for the reflection-free fragment only. -/
def gbxLocal (V : Nat → Prop) : gbxFm → Prop
  | .atom n => V n
  | .bot => False
  | .imp φ ψ => gbxLocal V φ → gbxLocal V ψ
  | .cnj φ ψ => gbxLocal V φ ∧ gbxLocal V ψ
  | .box _ _ _ => True

/-- **Without reflection, foreign quotation cannot reveal a private fact.** -/
theorem gbxFreeSound (A : Bool → Nat → Bool) (i : Bool) (V : Nat → Prop)
    (hA : ∀ n, A i n = true → V n) (p : gbxCert) :
    ∀ φ, gbxFree p → gbxCheck A i p = some φ → gbxLocal V φ := by
  induction p with
  | base n =>
    intro φ _ hp
    by_cases ha : A i n = true
    · simp only [gbxCheck, ha, ↓reduceIte, Option.some.injEq] at hp
      subst φ
      exact hA n ha
    · simp [gbxCheck, ha] at hp
  | ak α β =>
    intro φ _ hp
    simp only [gbxCheck, Option.some.injEq] at hp
    subst φ
    exact fun h _ => h
  | ass α β γ =>
    intro φ _ hp
    simp only [gbxCheck, Option.some.injEq] at hp
    subst φ
    exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | mp p q ihp ihq =>
    intro φ hfree hp
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      cases α <;> try simp [gbxCheck, he] at hp
      case imp α β =>
        cases hf : gbxCheck A i q with
        | none => simp [hf] at hp
        | some γ =>
          by_cases hh : α = γ
          · subst γ
            simp only [hf, ↓reduceIte, Option.some.injEq] at hp
            subst φ
            exact (ihp _ hfree.1 he) (ihq _ hfree.2 hf)
          · simp [hf, hh] at hp
  | pair p q ihp ihq =>
    intro φ hfree hp
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      cases hf : gbxCheck A i q with
      | none => simp [gbxCheck, he, hf] at hp
      | some β =>
        simp only [gbxCheck, he, hf, Option.some.injEq] at hp
        subst φ
        exact ⟨ihp _ hfree.1 he, ihq _ hfree.2 hf⟩
  | left p ih =>
    intro φ hfree hp
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      cases α <;> try simp [gbxCheck, he] at hp
      case cnj α β =>
        subst φ
        exact (ih _ hfree he).1
  | right p ih =>
    intro φ hfree hp
    cases he : gbxCheck A i p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      cases α <;> try simp [gbxCheck, he] at hp
      case cnj α β =>
        subst φ
        exact (ih _ hfree he).2
  | quote j k p ih =>
    intro φ _ hp
    cases he : gbxCheck A j p with
    | none => simp [gbxCheck, he] at hp
    | some α =>
      by_cases hk : gbxCost p ≤ k
      · simp only [gbxCheck, he, hk, ↓reduceIte, Option.some.injEq] at hp
        subst φ
        exact True.intro
      · simp [gbxCheck, he, hk] at hp
  | refl j k α => intro φ hfree _; exact False.elim hfree

/-- **Either foreign atom requires reflection in the active reader derivation.** -/
theorem gbxReflectionNecessary :
    (∀ p, gbxCheck gbxAgents false p = some (.atom 1) → ¬ gbxFree p) ∧
    (∀ p, gbxCheck gbxAgents true p = some (.atom 0) → ¬ gbxFree p) := by
  constructor
  · intro p hp hfree
    have h := gbxFreeSound gbxAgents false (fun n => n = 0)
      (by intro n hn; simpa [gbxAgents] using hn) p (.atom 1) hfree hp
    change 1 = 0 at h
    cases h
  · intro p hp hfree
    have h := gbxFreeSound gbxAgents true (fun n => n = 1)
      (by intro n hn; simpa [gbxAgents] using hn) p (.atom 0) hfree hp
    change 0 = 1 at h
    cases h

end Gat
end TreeCalculus
