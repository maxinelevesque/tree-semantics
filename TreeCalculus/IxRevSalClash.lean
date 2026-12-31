/-
# Salikhmetov's literal contribution clashes and connectedness

**`Clash`** implements [Sal18, Definition 3]: equal nonempty multisets of
contributed equations. It does not include distinctness of the active pairs;
**`NoClash`** excludes clashes only between different active equations.
**`Rule.Connected`** implements Definition 4 using fresh, distinct boundary
names and nonempty name-disjoint multiset parts. **`Reversible`** combines
these two clauses of Definition 5 for literal scheme representatives.

**`equal_arity_clash`** proves the cross-substitution calculation in
Proposition 7, without restrictions on principal ports in rule bodies.
**`reversible_equal_positive_arity`** gives its consequence for different
unordered symbol pairs. **`reversible_iff_rules_and_arities`** proves the
algebraic classification of Proposition 8 for deterministic literal tables.
The arguments of these algebraic predicates have correct agent arities and
linear name use. Scheme freshness is a separate condition.

Not proved here. Propositions 4–6, the equivalence with strong upward
confluence of `Step`, and invariance under independently chosen alpha variants
are not established. The literal predicates in this file are not asserted
equivalent to predicates on configurations modulo bound-name renaming.
-/
import TreeCalculus.IxRevSalSyntax

namespace TreeCalculus.Ix.Rev.Sal

/-- [Sal18, Definition 3]. Distinctness is deliberately not part of clash. -/
def Clash {r s : Rule S} (p : Instance r) (q : Instance s) : Prop :=
  p.contribution.Perm q.contribution ∧ p.contribution ≠ []

namespace Instance

/-- A well-shaped rule contributes exactly its total auxiliary arity. -/
theorem contribution_length {r : Rule S} (hr : r.patterns.length = r.arity)
    (p : Instance r) : p.contribution.length = r.arity := by
  simp [contribution, List.length_zipWith, p.length_eq, hr]

/-- Equal active equations have the same unordered pair of symbols. -/
theorem sameKinds_of_equation_eq {r s : Rule S} {p : Instance r} {q : Instance s}
    (h : p.equation = q.equation) : r.SameKinds s := by
  rcases (Equation.mk_eq_iff ..).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨(Term.agent.inj h₁).1, (Term.agent.inj h₂).1⟩
  · exact .inr ⟨(Term.agent.inj h₁).1, (Term.agent.inj h₂).1⟩

end Instance

namespace Clash

theorem symm {r s : Rule S} {p : Instance r} {q : Instance s}
    (h : Clash p q) : Clash q p :=
  ⟨h.1.symm, fun he => h.2 (h.1.trans (List.Perm.of_eq he)).eq_nil⟩

/-- A clash requires equal positive total arities [Sal18, Proposition 8 proof]. -/
theorem arities {r s : Rule S} (hr : r.patterns.length = r.arity)
    (hs : s.patterns.length = s.arity) {p : Instance r} {q : Instance s}
    (h : Clash p q) : r.arity = s.arity ∧ 0 < r.arity := by
  have he := h.1.length_eq
  rw [p.contribution_length hr, q.contribution_length hs] at he
  refine ⟨he, ?_⟩
  have hn : p.contribution.length ≠ 0 := by
    intro hz
    exact h.2 (List.eq_nil_of_length_eq_zero hz)
  rw [p.contribution_length hr] at hn
  omega

end Clash

/-- [Sal18, Definition 5, first clause], for literal scheme representatives. -/
def NoClash (T : List (Rule S)) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, ∀ p : Instance r, ∀ q : Instance s,
    p.WF → q.WF → Clash p q → p.equation = q.equation

/-- A multiset splits into two nonempty parts with disjoint name supports. -/
def NameSplit (es : List (Equation K)) : Prop :=
  ∃ a b : List (Equation K), es.Perm (a ++ b) ∧ a ≠ [] ∧ b ≠ [] ∧
    ∀ n, (∃ e ∈ a, Equation.Occurs n e) →
      (∃ e ∈ b, Equation.Occurs n e) → False

namespace Rule

/-- [Sal18, Definition 4]: fresh boundary names permit a name-disjoint split.
Using an existential choice of fresh distinct names avoids a particular
enumeration or a bound on the rule's internal names. -/
def Disconnected (r : Rule S) : Prop :=
  ∃ p : Instance r, (∃ ns : List Nat, ns.Nodup ∧ p.args = ns.map Term.name) ∧
    p.Fresh ∧ NameSplit p.contribution

/-- [Sal18, Definition 4], including the vacuously connected empty case. -/
def Connected (r : Rule S) : Prop := ¬ r.Disconnected

/-- [Sal18, Definition 7], for one literal scheme representative. -/
def Reversible (r : Rule S) : Prop :=
  r.Connected ∧ ∀ p q : Instance r, p.WF → q.WF → Clash p q → p.equation = q.equation

end Rule

/-- [Sal18, Definition 5], on the literal contributions defined above. -/
def Reversible (T : List (Rule S)) : Prop :=
  NoClash T ∧ ∀ r ∈ T, r.Connected

/-- The interaction-system convention of at most one rule per symbol pair. -/
def Deterministic (T : List (Rule S)) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, r.SameKinds s → r = s

/-- Distinct rules cannot share positive arity [Sal18, Proposition 7]. -/
def UniquePositiveArity (T : List (Rule S)) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, r.arity = s.arity → 0 < r.arity → r = s

/-- Cross-plug the patterns of `s` into `r`, as in [Sal18, Proposition 7]. -/
def crossInstance (r s : Rule S) (h : s.patterns.length = r.arity) : Instance r :=
  ⟨s.patterns, h⟩

/-- The equation calculation in [Sal18, Proposition 7]. Unlike a comparison
of whole reducts, this compares only each pair's contributed occurrence. -/
theorem equal_arity_clash {r s : Rule S}
    (hr : r.patterns.length = r.arity) (hs : s.patterns.length = s.arity)
    (he : r.arity = s.arity) (hp : 0 < r.arity) :
    Clash (crossInstance r s (hs.trans he.symm))
      (crossInstance s r (hr.trans he)) := by
  constructor
  · apply List.Perm.of_eq
    exact List.zipWith_comm_of_comm Equation.mk_comm
  · intro hz
    have hl := (crossInstance r s (hs.trans he.symm)).contribution_length hr
    rw [hz] at hl
    simp only [List.length_nil] at hl
    omega

/-- Proposition 7's obstruction, without a determinism assumption: equal
positive arities force the same unordered symbol pair in a reversible table. -/
theorem reversible_equal_positive_arity {T : List (Rule S)} (hT : Reversible T)
    {r s : Rule S} (hrT : r ∈ T) (hsT : s ∈ T)
    (hr : r.WF) (hs : s.WF)
    (he : r.arity = s.arity) (hp : 0 < r.arity) : r.SameKinds s :=
  Instance.sameKinds_of_equation_eq
    (hT.1 r hrT s hsT
      (crossInstance r s (hs.1.trans he.symm))
      (crossInstance s r (hr.1.trans he))
      ⟨hs.2.1, fun n => by
        change s.names.count n ≤ 2
        rcases hs.2.2 n with hn | hn <;> omega⟩
      ⟨hr.2.1, fun n => by
        change r.names.count n ≤ 2
        rcases hr.2.2 n with hn | hn <;> omega⟩
      (equal_arity_clash hr.1 hs.1 he hp))

/-- [Sal18, Proposition 7], for deterministic literal tables. -/
theorem reversible_uniquePositiveArity {T : List (Rule S)}
    (hw : ∀ r ∈ T, r.WF) (hd : Deterministic T)
    (hT : Reversible T) : UniquePositiveArity T := by
  intro r hr s hs he hp
  exact hd r hr s hs (reversible_equal_positive_arity hT hr hs (hw r hr) (hw s hs) he hp)

/-- [Sal18, Proposition 8]: individual reversibility and unique positive
arities characterize reversibility, for deterministic literal tables. -/
theorem reversible_iff_rules_and_arities {T : List (Rule S)}
    (hw : ∀ r ∈ T, r.WF) (hd : Deterministic T) :
    Reversible T ↔ (∀ r ∈ T, r.Reversible) ∧ UniquePositiveArity T := by
  constructor
  · intro hT
    exact ⟨fun r hr => ⟨hT.2 r hr, hT.1 r hr r hr⟩,
      reversible_uniquePositiveArity hw hd hT⟩
  · rintro ⟨hl, hu⟩
    refine ⟨?_, fun r hr => (hl r hr).1⟩
    intro r hr s hs p q hp hq hc
    have ha := hc.arities (hw r hr).1 (hw s hs).1
    have he := hu r hr s hs ha.1 ha.2
    subst s
    exact (hl r hr).2 p q hp hq hc

/-- A common name in every equation excludes a name-disjoint split. -/
theorem not_nameSplit_of_common_name {es : List (Equation K)} (n : Nat)
    (h : ∀ e ∈ es, Equation.Occurs n e) : ¬ NameSplit es := by
  rintro ⟨a, b, hp, ha, hb, hd⟩
  cases a with
  | nil => exact ha rfl
  | cons e a =>
    cases b with
    | nil => exact hb rfl
    | cons f b =>
      have he : e ∈ es := hp.mem_iff.mpr (by simp)
      have hf : f ∈ es := hp.mem_iff.mpr (by simp)
      exact hd n ⟨e, by simp, h e he⟩ ⟨f, by simp, h f hf⟩

/-- Empty contributions never clash, even with themselves [Definition 3]. -/
theorem no_clash_zero_arity {r s : Rule S}
    (hr : r.patterns.length = r.arity) (hz : r.arity = 0)
    (p : Instance r) (q : Instance s) : ¬ Clash p q := by
  intro hc
  exact hc.2 (List.eq_nil_of_length_eq_zero ((p.contribution_length hr).trans hz))

/-- A rule covers this unordered symbol pair. -/
def Rule.Covers (r : Rule S) (a b : S.Kind) : Prop :=
  (r.left = a ∧ r.right = b) ∨ (r.left = b ∧ r.right = a)

/-- Every unordered symbol pair has an interaction rule [Sal18, section 4]. -/
def Complete (T : List (Rule S)) : Prop :=
  ∀ a b : S.Kind, ∃ r ∈ T, r.Covers a b

/-- Negation of the all-nullary condition in [Sal18, Definition 8]. -/
def Nontrivial (S : Signature) : Prop := ∃ a : S.Kind, 0 < S.arity a

private theorem covers_arity {r : Rule S} {a b : S.Kind} (h : r.Covers a b) :
    r.arity = S.arity a + S.arity b := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · simp only [Rule.arity, ha, hb]
  · simp only [Rule.arity, ha, hb, Nat.add_comm]

private theorem covers_cancel {r : Rule S} {a b c : S.Kind}
    (h : r.Covers a b) (g : r.Covers a c) : b = c := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
    rcases g with ⟨ga, gc⟩ | ⟨gc, ga⟩
  · exact hb.symm.trans gc
  · exact hb.symm.trans (ga.trans (ha.symm.trans gc))
  · exact hb.symm.trans (ga.trans (ha.symm.trans gc))
  · exact hb.symm.trans gc

/-- [Sal18, Proposition 9], reduced to the positive-arity uniqueness property.
A fixed symbol of positive arity can be used as the partner in both rules. -/
theorem complete_nontrivial_arity_injective {T : List (Rule S)}
    (hu : UniquePositiveArity T) (hc : Complete T) (hn : Nontrivial S)
    {a b : S.Kind} (he : S.arity a = S.arity b) : a = b := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨r, hr, hra⟩ := hc k a
  obtain ⟨s, hs, hsb⟩ := hc k b
  have hre := covers_arity hra
  have hse := covers_arity hsb
  have hrs : r = s := hu r hr s hs (by omega) (by omega)
  subst s
  exact covers_cancel hra hsb

/-- [Sal18, Proposition 9], for deterministic literal tables. -/
theorem reversible_complete_nontrivial_arity_injective {T : List (Rule S)}
    (hw : ∀ r ∈ T, r.WF) (hd : Deterministic T)
    (hT : Reversible T) (hc : Complete T) (hn : Nontrivial S)
    {a b : S.Kind} (he : S.arity a = S.arity b) : a = b :=
  complete_nontrivial_arity_injective (reversible_uniquePositiveArity hw hd hT) hc hn he

end TreeCalculus.Ix.Rev.Sal
