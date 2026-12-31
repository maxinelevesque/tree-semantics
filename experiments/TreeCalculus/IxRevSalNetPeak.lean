/-
# A distinct peak after one interaction and indirections

**`Overlap.plus_peak`** gives the two reductions
`⟨z | a(z)=b⟩ →+ ⟨f(e) | ⟩ ←+ ⟨z | k(z)=l(e)⟩` for the table
of `IxRevSalNetTable`. **`wellFormed`**, **`fresh`**, and
**`no_free_names`** check arities, linearity, variant freshness, and that
every name occurs twice or zero times. Thus the displayed peak does not
depend on fixing once-occurring names in W3 alpha. All interface order
and labels are explicit, with `z = 10` and the fresh rule name `x = 0`.

`interactions` and `indirections` separate the primitive edges. The second
path uses equation symmetry for `e=x`, following Jiresch 2012, section 2.2,
arXiv:1211.4102. The relation `→+` is [Sal18], arXiv:1806.07275v4, section 2.

Not proved here. The absence of a common predecessor is proved in
`IxRevSalNetObstruction`; this module only constructs the peak and its
invariants. No port-graph translation is supplied.
-/
import TreeCalculus.IxRevSalNetTable

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

def pairR : Instance capRule := ⟨[.name 10], rfl⟩
def pairS : Instance (stemRule 0) := ⟨[.name 10, ground], rfl⟩

/-- The first source has `a,b` and one interface wire, with no `f`. -/
def sourceR : Configuration signature := ⟨[.name 10], [pairR.equation]⟩
/-- The second source has `k,l,e` and the same interface, with no `f`. -/
def sourceS : Configuration signature := ⟨[.name 10], [pairS.equation]⟩
def resultR : Configuration signature :=
  ⟨[.name 10], [Equation.mk (.name 10) (sprout ground)]⟩
def resultS : Configuration signature :=
  ⟨[.name 10], [Equation.mk (.name 10) (sprout (.name 0)), Equation.mk ground (.name 0)]⟩
/-- The common target is a single `f`--`e` chain at the interface. -/
def target : Configuration signature := ⟨[sprout ground], []⟩

private theorem peak_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

private theorem sourceR_count (n : Nat) :
    sourceR.count n = [10].count n + [10].count n := by
  simp [Configuration.count, sourceR, Instance.equation_count, pairR, Term.names]

private theorem sourceS_count (n : Nat) :
    sourceS.count n = [10].count n + [10].count n := by
  simp [Configuration.count, sourceS, Instance.equation_count, pairS, Term.names, ground_names]

theorem sourceR_wf : sourceR.WF := by
  refine ⟨by simp [sourceR], ?_, ?_⟩
  · intro e he
    have he' : e = pairR.equation := List.mem_singleton.mp he
    subst e
    exact ⟨unary_wf .a rfl _ (Term.wf_name _ _),
      (Term.wf_agent signature .b []).mpr ⟨rfl, by simp⟩⟩
  · intro n
    change sourceR.count n ≤ 2
    rw [sourceR_count]
    by_cases h : 10 = n <;> simp [h]

theorem sourceS_wf : sourceS.WF := by
  refine ⟨by simp [sourceS], ?_, ?_⟩
  · intro e he
    have he' : e = pairS.equation := List.mem_singleton.mp he
    subst e
    exact ⟨unary_wf .k rfl _ (Term.wf_name _ _), unary_wf .l rfl _ ground_wf⟩
  · intro n
    change sourceS.count n ≤ 2
    rw [sourceS_count]
    by_cases h : 10 = n <;> simp [h]

theorem resultR_wf : resultR.WF := by
  refine ⟨by simp [resultR], ?_, ?_⟩
  · intro e he
    have he' : e = Equation.mk (.name 10) (sprout ground) := List.mem_singleton.mp he
    subst e
    exact ⟨Term.wf_name _ _, unary_wf .f rfl _ ground_wf⟩
  · intro n
    by_cases h : 10 = n <;>
      simp [resultR, peak_count_mk, Term.names, sprout_names, ground_names, h]

theorem resultS_wf : resultS.WF := by
  refine ⟨by simp [resultS], ?_, ?_⟩
  · intro e he
    simp only [resultS, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨Term.wf_name _ _, unary_wf .f rfl _ (Term.wf_name _ _)⟩
    · exact ⟨ground_wf, Term.wf_name _ _⟩
  · intro n
    by_cases h : 10 = n <;> by_cases h₀ : 0 = n <;>
      simp [resultS, peak_count_mk, Term.names, sprout_names, ground_names, h, h₀] <;>
      omega

theorem target_wf : target.WF := by
  refine ⟨?_, by simp [target], by simp [target, sprout_names, ground_names]⟩
  intro t ht
  have ht' : t = sprout ground := List.mem_singleton.mp ht
  subst t
  exact unary_wf .f rfl _ ground_wf

/-- Every displayed presentation has correct arities and linear wire names. -/
theorem wellFormed : sourceR.WF ∧ sourceS.WF ∧ resultR.WF ∧ resultS.WF ∧ target.WF :=
  ⟨sourceR_wf, sourceS_wf, resultR_wf, resultS_wf, target_wf⟩

private theorem peak_identity_variant (r : Rule S) : r.Renaming r := by
  refine ⟨id, fun _ _ h => h, rfl, rfl, ?_⟩
  have hi : Term.rename (K := S.Kind) id = id := funext Term.rename_id
  rw [hi, List.map_id]

/-- The internal name of the second rule is fresh for both its actual terms. -/
theorem fresh : pairR.Fresh ∧ pairS.Fresh := by
  constructor <;> simp [Instance.Fresh, pairR, pairS, capRule, stemRule,
    Rule.names, sprout_names, ground_names, Term.names]

/-- One interaction on each side, with its complete contribution retained. -/
theorem interactions : Interaction table sourceR resultR ∧ Interaction table sourceS resultS := by
  constructor
  · exact ⟨capRule, by simp [table], capRule, peak_identity_variant _, capRule_wf,
      pairR, [], fresh.1, sourceR_wf, resultR_wf, rfl, .refl _, .refl _⟩
  · exact ⟨stemRule 0, by simp [table], stemRule 0, peak_identity_variant _, stemRule_wf 0,
      pairS, [], fresh.2, sourceS_wf, resultS_wf, rfl, .refl _, .refl _⟩

/-- The first edge also belongs to the singleton table, used to isolate
the coincident-arm defect independently of any rule overlap. -/
theorem singleton_interaction : Interaction [capRule] sourceR resultR :=
  ⟨capRule, List.mem_cons_self, capRule, peak_identity_variant _, capRule_wf,
    pairR, [], fresh.1, sourceR_wf, resultR_wf, rfl, .refl _, .refl _⟩

/-- Eliminating the fresh internal wire, then the interface wire, gives
the very same target presentation. -/
theorem indirections : Indirection resultS resultR ∧ Indirection resultR target := by
  constructor
  · refine ⟨0, ground, [Equation.mk (.name 10) (sprout (.name 0))],
      by simp [ground_names], .inr ⟨_, List.mem_cons_self, ?_⟩,
      resultS_wf, resultR_wf, ?_, ?_, ?_⟩
    · simp [sprout_names, Term.names]
    · change [Equation.mk (.name 10) (sprout (.name 0)), Equation.mk ground (.name 0)].Perm _
      rw [Equation.mk_comm ground (.name 0)]
      exact List.Perm.swap _ _ []
    · simp [resultR, resultS, Term.subst]
    · have hs : Term.subst 0 ground (sprout (.name 0)) = sprout ground := by
        change Term.subst (K := Kind) 0 (.agent .e []) (.agent .f [.name 0]) =
          .agent .f [.agent .e []]
        simp [Term.subst]
      simp [resultR, hs, Term.subst]
  · refine ⟨10, sprout ground, [], by simp [sprout_names, ground_names],
      .inl (by simp [resultR, Term.names]), resultR_wf, target_wf,
      .refl _, ?_, .refl _⟩
    simp [target, resultR, Term.subst]

/-- A common `→+` reduct of the two sources, with one interaction each. -/
theorem plus_peak : Repair.InteractionPlus table sourceR target ∧
    Repair.InteractionPlus table sourceS target :=
  ⟨Repair.InteractionPlus.of_interaction_indirection interactions.1 indirections.2,
    ⟨resultS, 2, interactions.2, .step indirections.1 (.single indirections.2)⟩⟩

/-- No displayed source or target has a once-occurring free wire label. -/
theorem no_free_names :
    (∀ n, ¬ sourceR.Free n) ∧ (∀ n, ¬ sourceS.Free n) ∧ (∀ n, ¬ target.Free n) := by
  constructor
  · intro n
    by_cases h : 10 = n <;> simp [Configuration.Free, sourceR_count, h]
  · constructor
    · intro n
      by_cases h : 10 = n <;> simp [Configuration.Free, sourceS_count, h]
    · intro n
      simp [Configuration.Free, Configuration.count, target, sprout_names, ground_names]

end TreeCalculus.Ix.Rev.Sal.Net.Overlap
