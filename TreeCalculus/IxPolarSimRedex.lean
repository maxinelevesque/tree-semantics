/-
# Identifying the particular textual interaction behind an Ix firing

`deltaRule` and `epsilonRule` select the consumer-first constructor rules.
**`named_step_cases`** identifies the consumer, its input constructor, both
Ix names, and the rule of a given firing on a structural representative.
Unlike enabledness reflection, this result retains the actual redex.
**`named_dup_enabled`** and **`named_era_enabled`** enable the corresponding
canonical firing with those same names.

Not proved here. The reducts are not yet related. Identifying a source redex
does not construct the updated occurrence naming or prove wire surgery.
-/
import TreeCalculus.IxPolarSimNormal
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ix.Polar

/-- The duplicator rule selected by an input head; ports are excluded at use sites. -/
def deltaRule : INet.W → Rule netsSignature
  | .stem _ => netsDeltaStem
  | .fork _ _ => netsDeltaFork
  | _ => netsDeltaLeaf

/-- The eraser rule selected by an input head; ports are excluded at use sites. -/
def epsilonRule : INet.W → Rule netsSignature
  | .stem _ => netsEpsilonStem
  | .fork _ _ => netsEpsilonFork
  | _ => netsEpsilonLeaf

theorem deltaRule_mem (t : INet.W) : deltaRule t ∈ netsTable := by
  cases t <;> simp only [deltaRule] <;> decide

theorem epsilonRule_mem (t : INet.W) : epsilonRule t ∈ netsTable := by
  cases t <;> simp only [epsilonRule] <;> decide

theorem deltaRule_left (t : INet.W) : (deltaRule t).left = .delta := by
  cases t <;> rfl

theorem epsilonRule_left (t : INet.W) : (epsilonRule t).left = .epsilon := by
  cases t <;> rfl

theorem deltaRule_right {t : INet.W} (ht : t.isCons = true) :
    headKind t = some (deltaRule t).right := by
  cases t <;> first | rfl | cases ht

theorem epsilonRule_right {t : INet.W} (ht : t.isCons = true) :
    headKind t = some (epsilonRule t).right := by
  cases t <;> first | rfl | cases ht

private theorem head_producer {t : INet.W} (ht : t.isCons = true)
    (ν : TextAgent → Name) (r : TextRoot) :
    producerPort ν r [] t = .principal (ν (.cons r [])) := by
  cases t <;> first | rfl | cases ht

private theorem delta_oriented {t : INet.W} (ht : t.isCons = true) (a b : Name) :
    Oriented (deltaRule t) a b := by
  apply Or.inl
  cases t <;> simp_all [deltaRule, netsDeltaLeaf, netsDeltaStem, netsDeltaFork, INet.W.isCons]
  all_goals intro h; cases h

private theorem epsilon_oriented {t : INet.W} (ht : t.isCons = true) (a b : Name) :
    Oriented (epsilonRule t) a b := by
  apply Or.inl
  cases t <;> simp_all [epsilonRule, netsEpsilonLeaf, netsEpsilonStem, netsEpsilonFork,
    INet.W.isCons]
  all_goals intro h; cases h

/-- An explicit named duplicator redex, retaining its rule and both endpoints. -/
theorem named_dup_enabled {N : INet.Net} {M : Net netsSignature}
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true) :
    Enabled M (deltaRule t) (ν.name (.dup n)) (ν.name (.cons (.dup n) [])) := by
  have hp : (N.dup n).isSome := by simp [hn]
  refine ⟨?_, ?_, ?_, delta_oriented ht _ _⟩
  · rw [deltaRule_left]
    exact (ha _ _).2 ⟨.dup n, ⟨hp, rfl⟩, rfl⟩
  · exact (ha _ _).2 ⟨.cons (.dup n) [], ⟨t, ⟨t, hn, rfl⟩, deltaRule_right ht⟩, rfl⟩
  · exact (hw _ _).2 (.inr ⟨.dup n, [], t, ⟨t, hn, rfl⟩,
      .dup n hp, head_producer ht _ _⟩)

/-- An explicit named eraser redex, retaining its rule and both endpoints. -/
theorem named_era_enabled {N : INet.Net} {M : Net netsSignature}
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p)
    {n : INet.Name} {t : INet.W} (hn : N.era n = some t) (ht : t.isCons = true) :
    Enabled M (epsilonRule t) (ν.name (.era n)) (ν.name (.cons (.era n) [])) := by
  have hp : (N.era n).isSome := by simp [hn]
  refine ⟨?_, ?_, ?_, epsilon_oriented ht _ _⟩
  · rw [epsilonRule_left]
    exact (ha _ _).2 ⟨.era n, ⟨hp, rfl⟩, rfl⟩
  · exact (ha _ _).2 ⟨.cons (.era n) [], ⟨t, ⟨t, hn, rfl⟩, epsilonRule_right ht⟩, rfl⟩
  · exact (hw _ _).2 (.inr ⟨.era n, [], t, ⟨t, hn, rfl⟩,
      .era n hp, head_producer ht _ _⟩)

private theorem rule_left_consumer {r : Rule netsSignature} (hr : r ∈ netsTable) :
    r.left = .delta ∨ r.left = .epsilon := by
  simp only [netsTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact .inl rfl | exact .inr rfl

private theorem cons_not_consumer {N : INet.Net} {r : TextRoot} {pos : List Bool}
    {k : NetsKind} (hk : TextKind N (.cons r pos) k) :
    k ≠ .delta ∧ k ≠ .epsilon := by
  obtain ⟨w, _, hw⟩ := hk
  cases w <;> simp [headKind] at hw
  all_goals subst k; decide

private theorem input_of_principal {N : INet.Net} {M : Net netsSignature}
    (ν : TextAgent → Name)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν p q ∨ TextEdge N ν q p)
    {r : TextRoot} {x : TextAgent} {t : INet.W} {b : Name}
    (ho : rootWire N r = some t) (hs : SinkAt N ν r [] (.principal (ν x)))
    (hj : M.wire (.principal (ν x)) = some (.principal b)) :
    t.isCons = true ∧ b = ν (.cons r []) := by
  have he : TextEdge N ν (producerPort ν r [] t) (.principal (ν x)) :=
    ⟨r, [], t, ⟨t, ho, rfl⟩, hs, rfl⟩
  have hp := (hw _ _).2 (.inr he)
  have eq := Option.some.inj (hj.symm.trans hp)
  cases t <;> simp_all [producerPort, INet.W.isCons]

/-- Every firing has the particular textual source, pair of names and rule
shown below. This is stronger than existence of an unspecified textual step. -/
theorem named_step_cases {N : INet.Net} {M : Net netsSignature}
    (ν : AgentNaming N)
    (ha : ∀ a k, M.agents a = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = a)
    (hw : ∀ p q, M.wire p = some q ↔ TextEdge N ν.name p q ∨ TextEdge N ν.name q p)
    {r : Rule netsSignature} {a b : Name} (hr : r ∈ netsTable) (he : Enabled M r a b) :
    (∃ n t, N.dup n = some t ∧ t.isCons = true ∧ a = ν.name (.dup n) ∧
      b = ν.name (.cons (.dup n) []) ∧ r = deltaRule t) ∨
    (∃ n t, N.era n = some t ∧ t.isCons = true ∧ a = ν.name (.era n) ∧
      b = ν.name (.cons (.era n) []) ∧ r = epsilonRule t) := by
  obtain ⟨x, hx, ex⟩ := (ha _ _).1 he.left
  subst a
  cases x with
  | dup n =>
    have hn := hx.1
    cases hnw : N.dup n with
    | none => simp [hnw] at hn
    | some t =>
      obtain ⟨ht, rfl⟩ := input_of_principal ν.name hw (r := .dup n) hnw (.dup n hn) he.joined
      have hd := named_dup_enabled ν ha hw hnw ht
      have hl : r.left = (deltaRule t).left := Option.some.inj (he.left.symm.trans hd.left)
      have hr' : r.right = (deltaRule t).right := Option.some.inj (he.right.symm.trans hd.right)
      have er := deterministic_unique netsTable_deterministic hr (deltaRule_mem t) (.inl ⟨hl, hr'⟩)
      exact .inl ⟨n, t, hnw, ht, rfl, rfl, er⟩
  | era n =>
    have hn := hx.1
    cases hnw : N.era n with
    | none => simp [hnw] at hn
    | some t =>
      obtain ⟨ht, rfl⟩ := input_of_principal ν.name hw (r := .era n) hnw (.era n hn) he.joined
      have hd := named_era_enabled ν ha hw hnw ht
      have hl : r.left = (epsilonRule t).left := Option.some.inj (he.left.symm.trans hd.left)
      have hr' : r.right = (epsilonRule t).right := Option.some.inj (he.right.symm.trans hd.right)
      have er := deterministic_unique netsTable_deterministic hr (epsilonRule_mem t) (.inl ⟨hl, hr'⟩)
      exact .inr ⟨n, t, hnw, ht, rfl, rfl, er⟩
  | cons r pos =>
    obtain ⟨hd, he'⟩ := cons_not_consumer hx
    rcases rule_left_consumer hr with hk | hk
    · exact False.elim (hd hk)
    · exact False.elim (he' hk)

end TreeCalculus.Ix.Polar
