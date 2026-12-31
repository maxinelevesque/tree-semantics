/-
# The compound peak closes under `→+` and under free-name renaming

**`Repair.Compound.closes_up_to_indirection`** exhibits a common predecessor
under [Sal18, §2]'s one-interaction-then-indirections relation. Each arm
has exactly one interaction and one indirection, with the original free
labels fixed. **`free_renaming_sources`** checks that `(0 1)(10 11)` maps
the first source to the second. **`closes_under_free_renaming`** gives
strict indirection arms when target representatives may rename free names.
The strict obstruction in `IxRevSalRepairCounterexample` therefore depends
on W3's convention fixing once-occurring names `10` and `11`.

The refuted reading is strict one-step Definition 2 over the textual
calculus, with indirection as a step and W3's fixed-free-name alpha.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] is A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 .

Not proved here. No convention-independent compound counterexample is
claimed. Whether Proposition 6 holds for nets or for `→+` remains open
in this development. Neither this closure nor the containment closure
fills the case-2 inference gap in the paper's proof.
-/
import TreeCalculus.IxRevSalRepairCompound
import TreeCalculus.IxRevSalRepairPlus

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Compound

/-- The first active pair in the common predecessor has external label `10`. -/
def closingPair₀ : Instance (rule 0) := ⟨[.name 2, .name 10], rfl⟩

/-- The second active pair has external label `11`; their wire name is `2`. -/
def closingPair₁ : Instance (rule 1) := ⟨[.name 2, .name 11], rfl⟩

/-- Two `a` self-pairs joined at an auxiliary wire, with free labels retained. -/
def plusPredecessor : Configuration signature :=
  ⟨[], [closingPair₀.equation, closingPair₁.equation]⟩

/-- Contracting the second pair introduces `1`, then eliminating `2` gives source 0. -/
def leftReduct : Configuration signature :=
  ⟨[], [Equation.mk (.name 2) (bud 1), rightRest, closingPair₀.equation]⟩

/-- Contracting the first pair introduces `0`, then eliminating `2` gives source 1. -/
def rightReduct : Configuration signature :=
  ⟨[], [Equation.mk (.name 2) (bud 0), leftRest, closingPair₁.equation]⟩

private theorem compound_plus_unary_wf (k : Kind) (n : Nat) :
    (Term.agent k [.name n]).WF signature :=
  (Term.wf_agent ..).mpr ⟨rfl, by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ Term.wf_name _ _⟩

private theorem compound_plus_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

/-- The common predecessor and both intermediate reducts are linear and well formed. -/
theorem plus_wellFormed : plusPredecessor.WF ∧ leftReduct.WF ∧ rightReduct.WF := by
  have hp : closingPair₀.equation.WF signature :=
    ⟨compound_plus_unary_wf .a 2, compound_plus_unary_wf .a 10⟩
  have hq : closingPair₁.equation.WF signature :=
    ⟨compound_plus_unary_wf .a 2, compound_plus_unary_wf .a 11⟩
  refine ⟨⟨by simp [plusPredecessor], ?_, ?_⟩,
    ⟨by simp [leftReduct], ?_, ?_⟩, ⟨by simp [rightReduct], ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact (List.mem_singleton.mp he) ▸ hq
  · intro n
    change 0 + (closingPair₀.equation.count n + (closingPair₁.equation.count n + 0)) ≤ 2
    rw [Instance.equation_count, Instance.equation_count]
    simp only [closingPair₀, closingPair₁, List.flatMap_cons, List.flatMap_nil,
      Term.names, List.append_nil, List.singleton_append]
    by_cases h₂ : 2 = n <;> by_cases h₁₀ : 10 = n <;>
      by_cases h₁₁ : 11 = n <;> simp [h₂, h₁₀, h₁₁] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Term.wf_name _ _, compound_plus_unary_wf .f 1⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨Term.wf_name _ _, compound_plus_unary_wf .f 1⟩
      · exact (List.mem_singleton.mp he) ▸ hp
  · intro n
    change 0 + ((Equation.mk (.name 2) (bud 1)).count n +
      (rightRest.count n + (closingPair₀.equation.count n + 0))) ≤ 2
    rw [Instance.equation_count]
    simp only [closingPair₀, rightRest, compound_plus_count_mk, bud_names,
      List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil,
      List.singleton_append]
    by_cases h₁ : 1 = n <;> by_cases h₂ : 2 = n <;>
      by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₁, h₂, h₁₀, h₁₁] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Term.wf_name _ _, compound_plus_unary_wf .f 0⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨Term.wf_name _ _, compound_plus_unary_wf .f 0⟩
      · exact (List.mem_singleton.mp he) ▸ hq
  · intro n
    change 0 + ((Equation.mk (.name 2) (bud 0)).count n +
      (leftRest.count n + (closingPair₁.equation.count n + 0))) ≤ 2
    rw [Instance.equation_count]
    simp only [closingPair₁, leftRest, compound_plus_count_mk, bud_names,
      List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil,
      List.singleton_append]
    by_cases h₀ : 0 = n <;> by_cases h₂ : 2 = n <;>
      by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₂, h₁₀, h₁₁] <;> omega

/-- Contracting opposite pairs gives the two displayed intermediate reducts. -/
theorem closing_interactions : Interaction [rule 0] plusPredecessor leftReduct ∧
    Interaction [rule 0] plusPredecessor rightReduct := by
  constructor
  · refine ⟨rule 0, by simp, rule 1, variant 1, rule_wf 1, closingPair₁,
      [closingPair₀.equation], ?_, plus_wellFormed.1, plus_wellFormed.2.1,
      rfl, List.Perm.swap _ _ [], .refl _⟩
    simp [Instance.Fresh, closingPair₁, rule, Rule.names, bud_names, Term.names]
  · refine ⟨rule 0, by simp, rule 0, variant 0, rule_wf 0, closingPair₀,
      [closingPair₁.equation], ?_, plus_wellFormed.1, plus_wellFormed.2.2,
      rfl, .refl _, .refl _⟩
    simp [Instance.Fresh, closingPair₀, rule, Rule.names, bud_names, Term.names]

/-- The original sources are reached literally, with free labels `10` and `11` fixed. -/
theorem closing_indirections : Indirection leftReduct source₀ ∧
    Indirection rightReduct source₁ := by
  constructor
  · refine ⟨2, bud 1, [closingPair₀.equation, rightRest], by simp [bud_names],
      .inr ⟨closingPair₀.equation, List.mem_cons_self, ?_⟩,
      plus_wellFormed.2.1, wellFormed.1,
      List.Perm.cons _ (List.Perm.swap _ _ []), rfl, ?_⟩
    · change 2 ∈ (Term.agent Kind.a [.name 2]).names ∨
        2 ∈ (Term.agent Kind.a [.name 10]).names
      simp [Term.names]
    · have hp : Equation.subst 2 (bud 1) closingPair₀.equation = pair₀.equation := by
        change Equation.mk (K := Kind)
          (Term.subst 2 (.agent .f [.name 1]) (.agent .a [.name 2]))
          (Term.subst 2 (.agent .f [.name 1]) (.agent .a [.name 10])) =
            Equation.mk (.agent .a [.agent .f [.name 1]]) (.agent .a [.name 10])
        simp only [Term.subst_agent, List.map_cons, List.map_nil] <;> simp [Term.subst]
      have hr : Equation.subst 2 (bud 1) rightRest = rightRest := by
        change Equation.mk (K := Kind)
          (Term.subst 2 (.agent .f [.name 1]) (.name 11))
          (Term.subst 2 (.agent .f [.name 1]) (.agent .f [.name 1])) =
            Equation.mk (.name 11) (.agent .f [.name 1])
        simp only [Term.subst_agent, List.map_cons, List.map_nil] <;> simp [Term.subst]
      change [pair₀.equation, rightRest].Perm
        [Equation.subst 2 (bud 1) closingPair₀.equation,
          Equation.subst 2 (bud 1) rightRest]
      simpa only [hp, hr] using (List.Perm.refl [pair₀.equation, rightRest])
  · refine ⟨2, bud 0, [closingPair₁.equation, leftRest], by simp [bud_names],
      .inr ⟨closingPair₁.equation, List.mem_cons_self, ?_⟩,
      plus_wellFormed.2.2, wellFormed.2.1,
      List.Perm.cons _ (List.Perm.swap _ _ []), rfl, ?_⟩
    · change 2 ∈ (Term.agent Kind.a [.name 2]).names ∨
        2 ∈ (Term.agent Kind.a [.name 11]).names
      simp [Term.names]
    · have hp : Equation.subst 2 (bud 0) closingPair₁.equation = pair₁.equation := by
        change Equation.mk (K := Kind)
          (Term.subst 2 (.agent .f [.name 0]) (.agent .a [.name 2]))
          (Term.subst 2 (.agent .f [.name 0]) (.agent .a [.name 11])) =
            Equation.mk (.agent .a [.agent .f [.name 0]]) (.agent .a [.name 11])
        simp only [Term.subst_agent, List.map_cons, List.map_nil] <;> simp [Term.subst]
      have hl : Equation.subst 2 (bud 0) leftRest = leftRest := by
        change Equation.mk (K := Kind)
          (Term.subst 2 (.agent .f [.name 0]) (.name 10))
          (Term.subst 2 (.agent .f [.name 0]) (.agent .f [.name 0])) =
            Equation.mk (.name 10) (.agent .f [.name 0])
        simp only [Term.subst_agent, List.map_cons, List.map_nil] <;> simp [Term.subst]
      change [pair₁.equation, leftRest].Perm
        [Equation.subst 2 (bud 0) closingPair₁.equation,
          Equation.subst 2 (bud 0) leftRest]
      simpa only [hp, hl] using (List.Perm.refl [pair₁.equation, leftRest])

/-- The compound peak also closes under `→+`, even with W3's free labels fixed. -/
theorem closes_up_to_indirection : ∃ p, InteractionPlus [rule 0] p source₀ ∧
    InteractionPlus [rule 0] p source₁ :=
  ⟨plusPredecessor,
    InteractionPlus.of_interaction_indirection closing_interactions.1 closing_indirections.1,
    InteractionPlus.of_interaction_indirection closing_interactions.2 closing_indirections.2⟩

/-- Simultaneously exchange the two internal labels and the two free labels. -/
def freeSwapName (n : Nat) : Nat :=
  if n = 0 then 1 else if n = 1 then 0 else
    if n = 10 then 11 else if n = 11 then 10 else n

private theorem compound_plus_free_swap_involutive (n : Nat) :
    freeSwapName (freeSwapName n) = n := by
  by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;>
    by_cases h₁₀ : n = 10 <;> by_cases h₁₁ : n = 11 <;>
    simp [freeSwapName, h₀, h₁, h₁₀, h₁₁]

/-- The unrestricted permutation `(0 1)(10 11)`; it does not fix free names. -/
def freeSwap : NamePermutation :=
  ⟨freeSwapName, freeSwapName, compound_plus_free_swap_involutive,
    compound_plus_free_swap_involutive⟩

/-- The sources become the same presentation when free labels may be renamed. -/
theorem free_renaming_sources :
    (source₀.rename freeSwap.toFun).Equiv source₁ := by
  constructor
  · rfl
  · simp [Configuration.rename, source₀, source₁, Instance.equation,
      pair₀, pair₁, rule, signature, rightRest, leftRest, bud,
      Term.rename, freeSwap, freeSwapName]

/-- A strict common indirection predecessor exists when the second target
may be represented using an unrestricted name permutation. -/
theorem closes_under_free_renaming :
    ∃ p d, ∃ π : NamePermutation, Indirection p source₀ ∧ Indirection p d ∧
      (d.rename π.toFun).Equiv source₁ :=
  ⟨leftReduct, source₀, freeSwap, closing_indirections.1, closing_indirections.1,
    free_renaming_sources⟩

end Repair.Compound
end TreeCalculus.Ix.Rev.Sal
