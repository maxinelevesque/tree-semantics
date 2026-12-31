/-
# Textual combinators and the unary wire regression

The six **`combinators`** are the rules of [Sal18, Definition 3–4 examples],
with twisted gamma annihilation and untwisted delta annihilation.
**`gamma_delta_clash`** compares their actual nonempty equation contributions;
**`gamma_disconnected`** and **`delta_disconnected`** exhibit the two
name-disjoint components in Definition 4. Thus the table fails both clauses
of the literal Definition 5 predicate, rather than just a whole-net
predecessor-uniqueness test.

**`unary_reversible`** proves both Definition 5 clauses for the unary wire
scheme `A[x] ⋈ A[x]`. Equation orientation and exchange of the identical
agents are both accounted for. **`epsilon_no_clash`** checks the empty case
explicitly mentioned after Definition 3.

Not proved here. The equivalence between these textual tables and the
port-graph tables, or strong upward confluence of their full textual
reduction relations, is not established. The reversibility predicates use
the literal scheme-representative convention of `IxRevSalClash`.
-/
import TreeCalculus.IxRevSalClash

namespace TreeCalculus.Ix.Rev.Sal

/-- The three symbols of Lafont's interaction combinators. -/
inductive CombKind where
  | gamma | delta | epsilon
  deriving DecidableEq

abbrev combSignature : Signature where
  Kind := CombKind
  arity
    | .gamma => 2
    | .delta => 2
    | .epsilon => 0
  kindDecEq := inferInstance

/-- Twisted gamma annihilation [Sal18, Definition 4 example]. -/
def gammaRule : Rule combSignature :=
  ⟨.gamma, .gamma, [.name 0, .name 1, .name 1, .name 0]⟩

/-- Untwisted delta annihilation [Sal18, Definition 4 example]. -/
def deltaRule : Rule combSignature :=
  ⟨.delta, .delta, [.name 0, .name 1, .name 0, .name 1]⟩

/-- Connected duplication scheme displayed after [Sal18, Definition 4]. -/
def duplicationRule : Rule combSignature :=
  ⟨.gamma, .delta,
    [.agent .delta [.name 0, .name 1], .agent .delta [.name 2, .name 3],
     .agent .gamma [.name 0, .name 2], .agent .gamma [.name 1, .name 3]]⟩

def gammaEraseRule : Rule combSignature :=
  ⟨.gamma, .epsilon, [.agent .epsilon [], .agent .epsilon []]⟩

def deltaEraseRule : Rule combSignature :=
  ⟨.delta, .epsilon, [.agent .epsilon [], .agent .epsilon []]⟩

def epsilonRule : Rule combSignature := ⟨.epsilon, .epsilon, []⟩

/-- Lafont's six rules, in textual scheme form. -/
def combinators : List (Rule combSignature) :=
  [gammaRule, deltaRule, duplicationRule, gammaEraseRule, deltaEraseRule, epsilonRule]

/-- Both annihilations meet the arity and twice-used-name rule discipline. -/
theorem annihilations_wf : gammaRule.WF ∧ deltaRule.WF := by
  constructor <;> constructor
  · rfl
  · constructor
    · intro t ht
      simp only [gammaRule, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Term.wf_name _ _
    · intro n
      rw [show gammaRule.names = [0, 1, 1, 0] by
        simp [Rule.names, gammaRule, Term.names]]
      by_cases h₀ : n = 0
      · subst n; decide
      · by_cases h₁ : n = 1
        · subst n; decide
        · exact .inl (List.count_eq_zero.mpr (by simp [h₀, h₁]))
  · rfl
  · constructor
    · intro t ht
      simp only [deltaRule, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Term.wf_name _ _
    · intro n
      rw [show deltaRule.names = [0, 1, 0, 1] by
        simp [Rule.names, deltaRule, Term.names]]
      by_cases h₀ : n = 0
      · subst n; decide
      · by_cases h₁ : n = 1
        · subst n; decide
        · exact .inl (List.count_eq_zero.mpr (by simp [h₀, h₁]))

def gammaPair : Instance gammaRule :=
  ⟨[.name 10, .name 11, .name 12, .name 13], rfl⟩

def deltaPair : Instance deltaRule :=
  ⟨[.name 10, .name 11, .name 13, .name 12], rfl⟩

/-- The clashing pairs have correct arities and use each external name once. -/
theorem gamma_delta_pairs_wf : gammaPair.WF ∧ deltaPair.WF := by
  constructor
  · constructor
    · intro t ht
      simp only [gammaPair, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Term.wf_name _ _
    · intro n
      have he : gammaPair.args.flatMap Term.names = [10, 11, 12, 13] := by
        simp [gammaPair, Term.names]
      rw [he]
      have h := List.nodup_iff_count.mp (show [10, 11, 12, 13].Nodup by decide) n
      omega
  · constructor
    · intro t ht
      simp only [deltaPair, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact Term.wf_name _ _
    · intro n
      have he : deltaPair.args.flatMap Term.names = [10, 11, 13, 12] := by
        simp [deltaPair, Term.names]
      rw [he]
      have h := List.nodup_iff_count.mp (show [10, 11, 13, 12].Nodup by decide) n
      omega

/-- The specific gamma/gamma versus delta/delta clash of Definition 3. -/
theorem gamma_delta_clash : Clash gammaPair deltaPair := by
  constructor
  · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
  · intro h
    have hl := congrArg List.length h
    cases hl

theorem gamma_delta_different : gammaPair.equation ≠ deltaPair.equation := by
  intro h
  have hk := Instance.sameKinds_of_equation_eq h
  simp [Rule.SameKinds, gammaRule, deltaRule] at hk

/-- The clash uses fresh internal names, rather than a naming collision. -/
theorem gamma_delta_fresh : gammaPair.Fresh ∧ deltaPair.Fresh := by
  constructor <;> simp [Instance.Fresh, gammaPair, deltaPair, Rule.names,
    gammaRule, deltaRule, Term.names]

/-- Gamma annihilation has two name-disjoint equation components (Def. 4). -/
theorem gamma_disconnected : gammaRule.Disconnected := by
  refine ⟨gammaPair, ⟨[10, 11, 12, 13], by decide, rfl⟩, gamma_delta_fresh.1, ?_⟩
  refine ⟨[Equation.mk (.name 10) (.name 0), Equation.mk (.name 13) (.name 0)],
    [Equation.mk (.name 11) (.name 1), Equation.mk (.name 12) (.name 1)],
    ?_, by simp, by simp, ?_⟩
  · exact List.Perm.cons _ (List.perm_middle (l₁ := [_, _]) (l₂ := []))
  · intro n hn hm
    simp [Term.names] at hn hm
    omega

/-- Delta annihilation is also disconnected (Def. 4). -/
theorem delta_disconnected : deltaRule.Disconnected := by
  refine ⟨deltaPair, ⟨[10, 11, 13, 12], by decide, rfl⟩, gamma_delta_fresh.2, ?_⟩
  refine ⟨[Equation.mk (.name 10) (.name 0), Equation.mk (.name 13) (.name 0)],
    [Equation.mk (.name 11) (.name 1), Equation.mk (.name 12) (.name 1)],
    ?_, by simp, by simp, ?_⟩
  · exact List.Perm.cons _ (List.Perm.swap _ _ [_])
  · intro n hn hm
    simp [Term.names] at hn hm
    omega

/-- Lafont's table fails the no-clash clause of Definition 5. -/
theorem combinators_not_noClash : ¬ NoClash combinators := by
  intro h
  exact gamma_delta_different (h gammaRule (by simp [combinators])
    deltaRule (by simp [combinators]) gammaPair deltaPair
    gamma_delta_pairs_wf.1 gamma_delta_pairs_wf.2 gamma_delta_clash)

/-- Lafont's table independently fails the connectedness clause. -/
theorem combinators_not_all_connected : ¬ (∀ r ∈ combinators, r.Connected) := by
  intro h
  exact h gammaRule (by simp [combinators]) gamma_disconnected

/-- Both clauses fail; either obstruction suffices. -/
theorem combinators_not_reversible : ¬ Reversible combinators :=
  fun h => combinators_not_noClash h.1

/-- Empty epsilon contributions cannot clash, even with themselves. -/
theorem epsilon_no_clash {r : Rule combSignature}
    (p : Instance epsilonRule) (q : Instance r) : ¬ Clash p q :=
  no_clash_zero_arity rfl rfl p q

/-- One unary symbol, used to distinguish textual clashes from net collisions. -/
def unarySignature : Signature where
  Kind := Unit
  arity := fun _ => 1
  kindDecEq := inferInstance

def unaryRule : Rule unarySignature := ⟨(), (), [.name 0, .name 0]⟩

private theorem unary_args (p : Instance unaryRule) :
    ∃ t u, p.args = [t, u] := by
  have hl : p.args.length = 2 := p.length_eq
  exact ⟨_, _, List.eq_getElem_of_length_eq_two p.args hl⟩

private theorem pair_perm {a b c d : K} (h : List.Perm [a, b] [c, d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      h.mem_iff.mp (List.mem_cons_self : a ∈ [a, b])
  rcases ha with ha | ha
  · subst c
    exact .inl ⟨rfl, List.singleton_perm_singleton.mp h.cons_inv⟩
  · subst d
    exact .inr ⟨rfl, List.singleton_perm_singleton.mp
      (h.trans (List.Perm.swap a c [])).cons_inv⟩

/-- The unary scheme has no distinct clashing placements: exchanging its
two arguments exchanges the identical agents in the unordered equation. -/
theorem unary_no_clash (p q : Instance unaryRule) (hc : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨t, u, hp⟩ := unary_args p
  obtain ⟨v, w, hq⟩ := unary_args q
  have he : List.Perm [Equation.mk t (.name 0), Equation.mk u (.name 0)]
      [Equation.mk v (.name 0), Equation.mk w (.name 0)] := by
    simpa only [Instance.contribution, hp, hq, unaryRule, List.zipWith_cons_cons,
      List.zipWith_nil_left] using hc.1
  rcases pair_perm he with ⟨ht, hu⟩ | ⟨ht, hu⟩
  · have ht' := Equation.mk_right_injective ht
    have hu' := Equation.mk_right_injective hu
    simp [Instance.equation, unaryRule, unarySignature, hp, hq, ht', hu']
  · have ht' := Equation.mk_right_injective ht
    have hu' := Equation.mk_right_injective hu
    unfold Instance.equation
    rw [hp, hq, ht', hu']
    exact Equation.mk_comm (Term.agent () [w]) (Term.agent () [v])

/-- Both contributed equations share the internal wire name (Definition 4). -/
theorem unary_connected : unaryRule.Connected := by
  rintro ⟨p, _, _, hs⟩
  obtain ⟨t, u, hp⟩ := unary_args p
  apply not_nameSplit_of_common_name 0 (es := p.contribution) ?_ hs
  intro e he
  simp only [Instance.contribution, hp, unaryRule, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [Term.names]

/-- The expected unary-wire regression, in literal Definition 5 form. -/
theorem unary_reversible : Reversible [unaryRule] := by
  constructor
  · intro r hr s hs p q _ _ hc
    have hr' : r = unaryRule := by simpa only [List.mem_singleton] using hr
    have hs' : s = unaryRule := by simpa only [List.mem_singleton] using hs
    subst r; subst s
    exact unary_no_clash p q hc
  · intro r hr
    have hr' : r = unaryRule := by simpa only [List.mem_singleton] using hr
    subst r
    exact unary_connected

end TreeCalculus.Ix.Rev.Sal
