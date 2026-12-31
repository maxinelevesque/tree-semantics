/-
# The containment example's no-clash property survives fresh variants

This checks a fidelity issue in our analysis of [Sal18, Proposition 6],
A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The clash criterion is Salikhmetov's;
the explicit-variant proof here is ours.

**`Repair.Containment.variant_no_clash_alpha`** proves that any two renamed
schemes from the containment table with equal nonempty contributions have
alpha-equivalent active-pair configurations. This includes independently
fresh variants; freshness is not needed for this particular table.
Cross-rule clashes are excluded by different contribution lengths. The
ground rule has no internal names. For two wire variants with different
internal names, a full clash forces the two closed pairs `k(x)=k(x)` and
`k(y)=k(y)`, which differ only by bound-name renaming.
**`variant_connected`** proves connectedness for every renamed table scheme;
**`deterministic`** checks uniqueness of the unordered interacting symbol pair.

Thus this example's strict-diamond obstruction is not explained by a
failure to transport literal no-clash to the chosen fresh variants.

Not proved here. No bridge for arbitrary literal reversible tables is
established. The comparison is of active-pair configurations modulo alpha;
it is not literal equality of independently renamed closed active pairs.
The strict-diamond counterexample itself is proved in
`IxRevSalRepairContainmentObstruction`.
-/
import TreeCalculus.IxRevSalRepairContainment

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Containment

private theorem containment_variants_pair_perm {a b c d : A}
    (h : List.Perm [a, b] [c, d]) :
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

private theorem containment_variants_closed_alpha (x y : Nat) :
    (Configuration.mk (S := signature) [] [Wire.active .k (.name x) (.name x)]).Alpha
      ⟨[], [Wire.active .k (.name y) (.name y)]⟩ := by
  by_cases hxy : x = y
  · subst y
    exact .refl _
  · let f : Nat → Nat := fun n => if n = x then y else if n = y then x else n
    have hf : ∀ n, f (f n) = n := by
      intro n
      by_cases hnx : n = x
      · subst n
        simp [f, Ne.symm hxy]
      · by_cases hny : n = y
        · subst n
          simp [f, Ne.symm hxy]
        · simp [f, hnx, hny]
    let π : NamePermutation := ⟨f, f, hf, hf⟩
    refine ⟨π, ?_, ?_⟩
    · intro n hn
      change 0 + ((Term.agent Kind.k [.name x]).names.count n +
        (Term.agent Kind.k [.name x]).names.count n + 0) = 1 at hn
      rw [Term.names_agent] at hn
      simp only [List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil] at hn
      omega
    · refine ⟨rfl, List.Perm.of_eq ?_⟩
      change [Equation.rename (K := Kind) f (Wire.active Kind.k (.name x) (.name x))] =
        [Wire.active Kind.k (.name y) (.name y)]
      have ht : Term.rename f (.agent (K := Kind) .k [.name x]) =
          .agent .k [.name y] := by
        rw [Term.rename]
        change Term.agent Kind.k [Term.rename f (.name x)] = _
        rw [Term.rename]
        simp only [f, ite_true]
      apply congrArg (fun e : Equation Kind => [e])
      change Equation.mk (Term.rename (K := Kind) f (.agent Kind.k [.name x]))
        (Term.rename (K := Kind) f (.agent Kind.k [.name x])) =
        Equation.mk (.agent Kind.k [.name y]) (.agent Kind.k [.name y])
      rw [ht]

private theorem containment_variants_wire_clash (x y : Nat)
    (p : Instance (Wire.rule (S := signature) .k x))
    (q : Instance (Wire.rule (S := signature) .k y)) (hc : Clash p q) :
    (Configuration.mk [] [p.equation]).Alpha (Configuration.mk [] [q.equation]) := by
  obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
  obtain ⟨c, d, hq⟩ : ∃ c d, q.args = [c, d] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two q.args q.length_eq⟩
  have he : List.Perm [Equation.mk a (.name x), Equation.mk b (.name x)]
      [Equation.mk c (.name y), Equation.mk d (.name y)] := by
    simpa only [Instance.contribution, Wire.rule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using hc.1
  by_cases hxy : x = y
  · subst y
    have heq : p.equation = q.equation := by
      rcases containment_variants_pair_perm he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' := Equation.mk_right_injective ha
        have hb' := Equation.mk_right_injective hb
        simp [Instance.equation, Wire.rule, signature, hp, hq, ha', hb']
      · have ha' := Equation.mk_right_injective ha
        have hb' := Equation.mk_right_injective hb
        unfold Instance.equation
        rw [hp, hq, ha', hb']
        exact Equation.mk_comm ..
    exact Configuration.Alpha.of_equiv
      ⟨rfl, List.Perm.of_eq (congrArg (fun e => [e]) heq)⟩
  · have hside : ∀ u v : Term signature.Kind,
        Equation.mk u (.name x) = Equation.mk v (.name y) →
        u = .name y ∧ v = .name x := by
      intro u v huv
      rcases (Equation.mk_eq_iff ..).mp huv with ⟨_, hn⟩ | ⟨hu, hv⟩
      · exact (hxy (Term.name.inj hn)).elim
      · exact ⟨hu, hv.symm⟩
    have habcd : a = .name y ∧ b = .name y ∧ c = .name x ∧ d = .name x := by
      rcases containment_variants_pair_perm he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(hside a c ha).1, (hside b d hb).1,
          (hside a c ha).2, (hside b d hb).2⟩
      · exact ⟨(hside a d ha).1, (hside b c hb).1,
          (hside b c hb).2, (hside a d ha).2⟩
    have hpe : p.equation = Wire.active .k (.name y) (.name y) := by
      simp [Instance.equation, Wire.rule, signature, hp, habcd.1, habcd.2.1, Wire.active]
    have hqe : q.equation = Wire.active .k (.name x) (.name x) := by
      simp [Instance.equation, Wire.rule, signature, hq, habcd.2.2.1, habcd.2.2.2,
        Wire.active]
    rw [hpe, hqe]
    exact containment_variants_closed_alpha y x

private theorem containment_variants_ground_shape {r : Rule signature}
    (h : groundRule.Renaming r) : r = groundRule := by
  obtain ⟨f, _, hl, hr, hp⟩ := h
  have hg : Term.rename f ground = ground := by
    change Term.rename f (Term.agent Kind.e []) = ground
    rw [Term.rename]
    rfl
  have hp' : r.patterns = [ground] := by
    simpa only [groundRule, List.map_cons, List.map_nil, hg] using hp
  cases r
  cases hl
  cases hr
  cases hp'
  rfl

private theorem containment_variants_wire_shape {r : Rule signature}
    (h : wireRule.Renaming r) : ∃ x, r = Wire.rule (S := signature) Kind.k x := by
  obtain ⟨f, _, hl, hr, hp⟩ := h
  have hn : Term.rename f (.name (K := signature.Kind) 0) = .name (f 0) := by
    rw [Term.rename]
  have hp' : r.patterns = [.name (f 0), .name (f 0)] := by
    simpa only [wireRule, List.map_cons, List.map_nil, hn] using hp
  refine ⟨f 0, ?_⟩
  cases r
  cases hl
  cases hr
  cases hp'
  rfl

/-- Literal no-clash transports to independently renamed schemes for this
specific table, with active pairs compared modulo bound-name alpha conversion. -/
theorem variant_no_clash_alpha {r s : Rule signature}
    (hr : ∃ r₀ ∈ table, r₀.Renaming r) (hs : ∃ s₀ ∈ table, s₀.Renaming s)
    (p : Instance r) (q : Instance s) (hc : Clash p q) :
    (Configuration.mk [] [p.equation]).Alpha (Configuration.mk [] [q.equation]) := by
  obtain ⟨r₀, hr₀, hrr⟩ := hr
  obtain ⟨s₀, hs₀, hss⟩ := hs
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr₀ hs₀
  rcases hr₀ with rfl | rfl
  · have hre := containment_variants_ground_shape hrr
    subst r
    rcases hs₀ with rfl | rfl
    · have hse := containment_variants_ground_shape hss
      subst s
      exact Configuration.Alpha.of_equiv
        ⟨rfl, List.Perm.of_eq (congrArg (fun e => [e]) (groundRule_no_clash p q hc))⟩
    · obtain ⟨y, hse⟩ := containment_variants_wire_shape hss
      subst s
      have ha := (hc.arities groundRule_wf.1
        (Wire.rule_wf (S := signature) Kind.k rfl y).1).1
      change 1 = 2 at ha
      omega
  · obtain ⟨x, hre⟩ := containment_variants_wire_shape hrr
    subst r
    rcases hs₀ with rfl | rfl
    · have hse := containment_variants_ground_shape hss
      subst s
      have ha := (hc.arities (Wire.rule_wf (S := signature) Kind.k rfl x).1
        groundRule_wf.1).1
      change 2 = 1 at ha
      omega
    · obtain ⟨y, hse⟩ := containment_variants_wire_shape hss
      subst s
      exact containment_variants_wire_clash x y p q hc

/-- Connectedness also holds for every independently renamed table scheme. -/
theorem variant_connected {r : Rule signature}
    (hr : ∃ r₀ ∈ table, r₀.Renaming r) : r.Connected := by
  obtain ⟨r₀, hr₀, hrr⟩ := hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  rcases hr₀ with rfl | rfl
  · have he := containment_variants_ground_shape hrr
    subst r
    exact groundRule_connected
  · obtain ⟨x, he⟩ := containment_variants_wire_shape hrr
    subst r
    rintro ⟨p, _, _, hs⟩
    obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
    apply not_nameSplit_of_common_name x ?_ hs
    intro e he
    simp only [Instance.contribution, Wire.rule, hp, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Term.names]

/-- The example also obeys the interaction-system uniqueness convention. -/
theorem deterministic : Deterministic table := by
  intro r hr s hs hk
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · rfl
  · simp [Rule.SameKinds, groundRule, wireRule] at hk
  · simp [Rule.SameKinds, groundRule, wireRule] at hk
  · rfl

end Repair.Containment
end TreeCalculus.Ix.Rev.Sal
