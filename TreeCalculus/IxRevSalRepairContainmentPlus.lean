/-
# The containment peak closes after one interaction and one indirection

**`Repair.Containment.closes_up_to_indirection`** gives a common predecessor
for the two sources of the containment peak under [Sal18, §2]'s `→+`.
It is `⟨1 | a(2)=b, k(2)=k(1)⟩`, the proposed
`P = ⟨z | A(w)=B, K(w)=K(z)⟩`. **`closing_interactions`** and
**`closing_indirections`** exhibit both two-step paths with well-formed
endpoints and fresh variants. The original obstruction concerns only
strict one-step Definition 2 over the textual calculus, counting
indirection as a step; this peak closes when indirections are invisible.

Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] is A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 .

Not proved here. Whether Proposition 6 holds for nets or for `→+` remains
open in this development. No general textual-to-graphical correspondence
is established. Closing this peak does not fill the case-2 inference gap
in the paper's proof.
-/
import TreeCalculus.IxRevSalRepairContainment
import TreeCalculus.IxRevSalRepairPlus

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Containment

/-- The ground interaction in the common predecessor uses wire name `2`. -/
def closingGroundPair : Instance groundRule := ⟨[.name 2], rfl⟩

/-- The wire interaction introduces `0`, fresh for auxiliaries `2` and `1`. -/
def closingWirePair : Instance wireRule := ⟨[.name 2, .name 1], rfl⟩

/-- A common predecessor for the containment peak (ours, not the paper's), with `z = 1`
and `w = 2`. -/
def plusPredecessor : Configuration signature :=
  ⟨[.name 1], [closingGroundPair.equation, closingWirePair.equation]⟩

/-- Contracting the wire pair leaves one indirection to the ground-rule source. -/
def wireReduct : Configuration signature :=
  ⟨[.name 1], [Equation.mk (.name 2) (.name 0), extra,
    closingGroundPair.equation]⟩

/-- Contracting the ground pair leaves one indirection to the wire-rule source. -/
def groundReduct : Configuration signature :=
  ⟨[.name 1], [Equation.mk (.name 2) ground, closingWirePair.equation]⟩

private theorem containment_plus_unary_wf (sym : Kind) (hk : signature.arity sym = 1)
    (n : Nat) : (Term.agent sym [.name n]).WF signature :=
  (Term.wf_agent ..).mpr ⟨hk.symm, by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ Term.wf_name _ _⟩

private theorem containment_plus_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

/-- All three new configurations satisfy arities and the linear name bound. -/
theorem plus_wellFormed : plusPredecessor.WF ∧ wireReduct.WF ∧ groundReduct.WF := by
  have hb : (Term.agent (K := Kind) .b []).WF signature :=
    (Term.wf_agent ..).mpr ⟨rfl, by intro t ht; cases ht⟩
  have hg : ground.WF signature :=
    (Term.wf_agent ..).mpr ⟨rfl, by intro t ht; cases ht⟩
  have hp : closingGroundPair.equation.WF signature :=
    ⟨containment_plus_unary_wf .a rfl 2, hb⟩
  have hq : closingWirePair.equation.WF signature :=
    ⟨containment_plus_unary_wf .k rfl 2, containment_plus_unary_wf .k rfl 1⟩
  have hf : ∀ t ∈ ([Term.name 1] : List (Term Kind)), t.WF signature := by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ Term.wf_name _ _
  refine ⟨⟨hf, ?_, ?_⟩, ⟨hf, ?_, ?_⟩, ⟨hf, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact (List.mem_singleton.mp he) ▸ hq
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      (closingGroundPair.equation.count n + (closingWirePair.equation.count n + 0)) ≤ 2
    rw [Instance.equation_count, Instance.equation_count]
    simp only [closingGroundPair, closingWirePair, List.flatMap_cons,
      List.flatMap_nil, Term.names, List.append_nil, List.singleton_append]
    by_cases h₁ : 1 = n <;> by_cases h₂ : 2 = n <;> simp [h₁, h₂] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Term.wf_name _ _, Term.wf_name _ _⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨Term.wf_name _ _, Term.wf_name _ _⟩
      · exact (List.mem_singleton.mp he) ▸ hp
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      ((Equation.mk (.name 2) (.name 0)).count n +
        (extra.count n + (closingGroundPair.equation.count n + 0))) ≤ 2
    rw [Instance.equation_count]
    simp only [closingGroundPair, extra, containment_plus_count_mk,
      List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;>
      by_cases h₂ : 2 = n <;> simp [h₀, h₁, h₂] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Term.wf_name _ _, hg⟩
    · exact (List.mem_singleton.mp he) ▸ hq
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      ((Equation.mk (.name 2) ground).count n + (closingWirePair.equation.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [closingWirePair, containment_plus_count_mk, ground_names,
      List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil,
      List.singleton_append]
    by_cases h₁ : 1 = n <;> by_cases h₂ : 2 = n <;> simp [h₁, h₂] <;> omega

/-- Each of the two active pairs can be contracted, using a fresh scheme. -/
theorem closing_interactions : Interaction table plusPredecessor wireReduct ∧
    Interaction table plusPredecessor groundReduct := by
  constructor
  · refine ⟨wireRule, by simp [table], wireRule, identity_variant _, wireRule_wf,
      closingWirePair, [closingGroundPair.equation], ?_, plus_wellFormed.1,
      plus_wellFormed.2.1, rfl, List.Perm.swap _ _ [], .refl _⟩
    simp [Instance.Fresh, closingWirePair, wireRule, Rule.names, Term.names]
  · refine ⟨groundRule, by simp [table], groundRule, identity_variant _, groundRule_wf,
      closingGroundPair, [closingWirePair.equation], ?_, plus_wellFormed.1,
      plus_wellFormed.2.2, rfl, .refl _, .refl _⟩
    simp [Instance.Fresh, groundRule, Rule.names, ground_names]

/-- Eliminating wire name `2` reaches the two original sources literally. -/
theorem closing_indirections : Indirection wireReduct source₀ ∧
    Indirection groundReduct source₁ := by
  constructor
  · refine ⟨2, .name 0, [closingGroundPair.equation, extra], by simp [Term.names],
      .inr ⟨closingGroundPair.equation, List.mem_cons_self, ?_⟩,
      plus_wellFormed.2.1, wellFormed.1,
      List.Perm.cons _ (List.Perm.swap _ _ []), ?_, ?_⟩
    · change 2 ∈ (Term.agent Kind.a [.name 2]).names ∨
        2 ∈ (Term.agent Kind.b []).names
      simp [Term.names]
    · simp [source₀, wireReduct, Term.subst]
    · have hp : Equation.subst 2 (.name 0) closingGroundPair.equation =
          pair₀.equation := by
        simp [Instance.equation, closingGroundPair, pair₀, groundRule,
          signature, Term.subst]
      have he : Equation.subst 2 (.name 0) extra = extra := by
        simp [extra, Term.subst]
      change [pair₀.equation, extra].Perm
        [Equation.subst 2 (.name 0) closingGroundPair.equation,
          Equation.subst 2 (.name 0) extra]
      simpa only [hp, he] using (List.Perm.refl [pair₀.equation, extra])
  · refine ⟨2, ground, [closingWirePair.equation], by simp [ground_names],
      .inr ⟨closingWirePair.equation, List.mem_cons_self, ?_⟩,
      plus_wellFormed.2.2, wellFormed.2.1, .refl _, ?_, ?_⟩
    · change 2 ∈ (Term.agent Kind.k [.name 2]).names ∨
        2 ∈ (Term.agent Kind.k [.name 1]).names
      simp [Term.names]
    · simp [source₁, groundReduct, Term.subst]
    · have hq : Equation.subst 2 ground closingWirePair.equation = pair₁.equation := by
        change Equation.mk (K := Kind)
          (Term.subst 2 (.agent .e []) (.agent .k [.name 2]))
          (Term.subst 2 (.agent .e []) (.agent .k [.name 1])) =
            Equation.mk (.agent .k [.agent .e []]) (.agent .k [.name 1])
        simp only [Term.subst_agent, List.map_cons, List.map_nil] <;> simp [Term.subst]
      change [pair₁.equation].Perm [Equation.subst 2 ground closingWirePair.equation]
      simpa only [hq] using (List.Perm.refl [pair₁.equation])

/-- The containment peak closes under the paper's `→+`; both arms have
exactly one interaction and exactly one indirection. -/
theorem closes_up_to_indirection : ∃ p, InteractionPlus table p source₀ ∧
    InteractionPlus table p source₁ :=
  ⟨plusPredecessor,
    InteractionPlus.of_interaction_indirection closing_interactions.1 closing_indirections.1,
    InteractionPlus.of_interaction_indirection closing_interactions.2 closing_indirections.2⟩

end Repair.Containment
end TreeCalculus.Ix.Rev.Sal
