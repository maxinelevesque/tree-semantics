/-
# Connectedness classification of all six textual combinator rules

**`duplication_connected`** certifies the connected example after
[Sal18, Definition 4] by paths through the four internal names.
Gamma and delta annihilation and both erasures are disconnected;
epsilon annihilation is connected with an empty contribution. Together with
`gamma_delta_clash` this classifies the two Definition 5 obstructions in
Lafont's table. **`combinators_wf`** verifies all six literal schemes and
**`unary_wf`** verifies the unary wire scheme.

Not proved here. A complete list of all self-clashes and cross-clashes,
strong upward confluence, alpha equivalence, and port-graph correspondence
are not established. No classification of the eager tree or LTC tables is
asserted.
-/
import TreeCalculus.IxRevSalExamples
import TreeCalculus.IxRevSalConnected

namespace TreeCalculus.Ix.Rev.Sal

private theorem binary_names (k : CombKind) (a b : Nat) :
    (Term.agent k [.name a, .name b]).names = [a, b] :=
  (Term.names_agent k _).trans (by simp [Term.names])

private theorem epsilon_names : (Term.agent CombKind.epsilon []).names = [] :=
  (Term.names_agent _ _).trans rfl

private theorem binary_occurs (t : Term CombKind) (k : CombKind) (a b n : Nat)
    (hn : n = a ∨ n = b) :
    Equation.Occurs n (Equation.mk t (.agent k [.name a, .name b])) := by
  apply (Equation.occurs_mk ..).mpr
  right
  rw [binary_names]
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hn

private theorem binary_wf (k : CombKind) (hk : combSignature.arity k = 2) (a b : Nat) :
    Term.WF combSignature (.agent k [.name a, .name b]) := by
  apply (Term.wf_agent combSignature k _).mpr
  refine ⟨hk.symm, ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact Term.wf_name _ _

private theorem epsilon_term_wf : Term.WF combSignature (.agent .epsilon []) :=
  (Term.wf_agent combSignature .epsilon []).mpr ⟨rfl, by simp⟩

private theorem four_terms {xs : List K} (h : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  obtain ⟨a, as, ha⟩ := List.exists_cons_of_length_eq_add_one (n := 3) h
  have h₃ : as.length = 3 := by rw [ha] at h; simp only [List.length_cons] at h; omega
  obtain ⟨b, bs, hb⟩ := List.exists_cons_of_length_eq_add_one (n := 2) h₃
  have h₂ : bs.length = 2 := by rw [hb] at h₃; simp only [List.length_cons] at h₃; omega
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_length_eq_add_one (n := 1) h₂
  have h₁ : cs.length = 1 := by rw [hc] at h₂; simp only [List.length_cons] at h₂; omega
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp h₁
  exact ⟨a, b, c, d, by rw [ha, hb, hc, hd]⟩

/-- The duplication scheme's equation-support graph is connected (Def. 4). -/
theorem duplication_connected : duplicationRule.Connected := by
  rintro ⟨p, _, _, hs⟩
  obtain ⟨a, b, c, d, hp⟩ := four_terms (show p.args.length = 4 from p.length_eq)
  let e₀ : Equation combSignature.Kind :=
    Equation.mk a (.agent .delta [.name 0, .name 1])
  let e₁ : Equation combSignature.Kind :=
    Equation.mk b (.agent .delta [.name 2, .name 3])
  let e₂ : Equation combSignature.Kind :=
    Equation.mk c (.agent .gamma [.name 0, .name 2])
  let e₃ : Equation combSignature.Kind :=
    Equation.mk d (.agent .gamma [.name 1, .name 3])
  let es := [e₀, e₁, e₂, e₃]
  have he : p.contribution = es := by
    simp [Instance.contribution, hp, duplicationRule, es, e₀, e₁, e₂, e₃]
  have hroot : ∀ e ∈ es, NamePath es e₀ e := by
    intro e hm
    have hm' : e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ := by simpa [es] using hm
    rcases hm' with rfl | rfl | rfl | rfl
    · exact .shared 0 (binary_occurs a .delta 0 1 0 (.inl rfl))
        (binary_occurs a .delta 0 1 0 (.inl rfl))
    · exact .trans
        (.shared 0 (binary_occurs a .delta 0 1 0 (.inl rfl))
          (binary_occurs c .gamma 0 2 0 (.inl rfl)))
        (show e₂ ∈ es by simp [es])
        (.shared 2 (binary_occurs c .gamma 0 2 2 (.inr rfl))
          (binary_occurs b .delta 2 3 2 (.inl rfl)))
    · exact .shared 0 (binary_occurs a .delta 0 1 0 (.inl rfl))
        (binary_occurs c .gamma 0 2 0 (.inl rfl))
    · exact .shared 1 (binary_occurs a .delta 0 1 1 (.inr rfl))
        (binary_occurs d .gamma 1 3 1 (.inl rfl))
  rw [he] at hs
  apply not_nameSplit_of_paths ?_ hs
  intro e hm f hn
  exact .trans (hroot e hm).symm (by simp [es]) (hroot f hn)

private theorem erase_disconnected (k : CombKind) (hk : combSignature.arity k = 2) :
    (Rule.mk (S := combSignature) k .epsilon
      [.agent .epsilon [], .agent .epsilon []]).Disconnected := by
  let r : Rule combSignature := ⟨k, .epsilon, [.agent .epsilon [], .agent .epsilon []]⟩
  let p : Instance r := ⟨[.name 10, .name 11], by
    change 2 = combSignature.arity k + 0
    omega⟩
  refine ⟨p, ⟨[10, 11], by decide, rfl⟩, ?_, ?_⟩
  · have hnames : r.names = [] := by
      simp only [Rule.names, r, List.flatMap_cons, List.flatMap_nil]
      rw [epsilon_names]
      rfl
    intro n hn
    rw [hnames] at hn
    cases hn
  · refine ⟨[Equation.mk (.name 10) (.agent .epsilon [])],
      [Equation.mk (.name 11) (.agent .epsilon [])], List.Perm.refl _,
      by simp, by simp, ?_⟩
    intro n hn hm
    simp [epsilon_names, Term.names] at hn hm
    omega

theorem gammaErase_disconnected : gammaEraseRule.Disconnected := erase_disconnected .gamma rfl

theorem deltaErase_disconnected : deltaEraseRule.Disconnected := erase_disconnected .delta rfl

/-- Definition 4 regards the empty contribution as connected. -/
theorem epsilon_connected : epsilonRule.Connected := by
  rintro ⟨p, _, _, hs⟩
  have he : p.contribution = [] :=
    List.eq_nil_of_length_eq_zero (p.contribution_length rfl)
  rw [he] at hs
  exact not_nameSplit_of_common_name 0 (by simp) hs

theorem duplication_wf : duplicationRule.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    simp only [duplicationRule, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact binary_wf .delta rfl 0 1
    · exact binary_wf .delta rfl 2 3
    · exact binary_wf .gamma rfl 0 2
    · exact binary_wf .gamma rfl 1 3
  · intro n
    rw [show duplicationRule.names = [0, 1, 2, 3, 0, 2, 1, 3] by
      simp only [Rule.names, duplicationRule, List.flatMap_cons, List.flatMap_nil]
      rw [binary_names, binary_names, binary_names, binary_names]
      rfl]
    by_cases h₀ : n = 0
    · subst n; decide
    · by_cases h₁ : n = 1
      · subst n; decide
      · by_cases h₂ : n = 2
        · subst n; decide
        · by_cases h₃ : n = 3
          · subst n; decide
          · exact .inl (List.count_eq_zero.mpr (by simp [h₀, h₁, h₂, h₃]))

private theorem erase_wf (k : CombKind) (hk : combSignature.arity k = 2) :
    (Rule.mk (S := combSignature) k .epsilon
      [.agent .epsilon [], .agent .epsilon []]).WF := by
  refine ⟨?_, ?_, ?_⟩
  · change 2 = combSignature.arity k + 0
    omega
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact epsilon_term_wf
  · intro n
    left
    simp only [Rule.names, List.flatMap_cons, List.flatMap_nil]
    rw [epsilon_names]
    rfl

theorem epsilon_wf : epsilonRule.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [epsilonRule]
  · intro n
    left
    simp [Rule.names, epsilonRule]

/-- All rules are arity-correct, with every internal name used twice. -/
theorem combinators_wf : ∀ r ∈ combinators, r.WF := by
  intro r hr
  simp only [combinators, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact annihilations_wf.1
  · exact annihilations_wf.2
  · exact duplication_wf
  · exact erase_wf .gamma rfl
  · exact erase_wf .delta rfl
  · exact epsilon_wf

theorem unary_wf : unaryRule.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    simp only [unaryRule, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact Term.wf_name _ _
  · intro n
    rw [show unaryRule.names = [0, 0] by simp [Rule.names, unaryRule, Term.names]]
    by_cases hn : n = 0
    · subst n; decide
    · exact .inl (List.count_eq_zero.mpr (by simp [hn]))

end TreeCalculus.Ix.Rev.Sal
