/-
# The containment peak has no strict textual common predecessor

This completes the containment example for one formal reading of [Sal18,
Proposition 6], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The reading is Definition 2 taken
literally over the textual calculus, counting each interaction and each
indirection, including interface substitution, as a separate step.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] does not specify equation orientation.

**`Repair.Containment.no_interaction_source₀`** excludes every interaction
into source 0, including all fresh variants. Any strict predecessor thus
has three equations by indirection. Every primitive step removes at most
one equation, so it cannot reach the one-equation source 1 as well.
Alpha conversion preserves equation counts.
**`no_common_predecessor`** proves the strict alpha-class obstruction;
**`no_literal_common_predecessor`** proves the literal version.
**`proposition6_counterexample`** packages well-formedness, reversibility,
and failure of the strict alpha-class diamond.
**`not_oneSidedOverlapClosure`** isolates the containment obligation.
`IxRevSalRepairContainmentPlus` proves that this very peak closes under
`→+`, via `⟨1 | a(2)=b, k(2)=k(1)⟩`, with one interaction and one
indirection per arm. It therefore closes when indirection is invisible.

Not proved here. Whether Proposition 6 holds for nets or under `→+`
remains open in this development; no failure of arbitrary-length upward
confluence is claimed. The companion `IxRevSalRepairContainmentVariants`
checks no-clash modulo alpha and connectedness for every independently
renamed scheme of this table; the general bridge for arbitrary tables
is not proved. The case-2 inference gap in the paper's proof remains.
-/
import TreeCalculus.IxRevSalRepairContainmentVariants
import TreeCalculus.IxRevSalRepairConnected

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Containment

/-- Bound-name renaming and equation permutation retain equation multiplicity. -/
theorem alpha_equation_length {c d : Configuration S} (h : c.Alpha d) :
    c.equations.length = d.equations.length := by
  obtain ⟨_, _, he⟩ := h
  simpa only [Configuration.rename, List.length_map] using he.2.length_eq

/-- Every indirection removes exactly one equation, including interface steps. -/
theorem indirection_equation_length {c d : Configuration S} (h : Indirection c d) :
    c.equations.length = d.equations.length + 1 := by
  obtain ⟨_, _, rest, _, _, _, _, he, _, ho⟩ := h
  have hc := he.length_eq
  have hd := ho.length_eq
  simp only [List.length_cons, List.length_map] at hc hd
  omega

/-- An interaction replaces one equation by a list; an indirection deletes one.
Thus any primitive step deletes at most one equation, for every table. -/
theorem step_equation_bound {T : List (Rule S)} {c d : Configuration S}
    (h : Step T c d) : c.equations.length ≤ d.equations.length + 1 := by
  rcases h with h | h
  · obtain ⟨_, _, s, _, hs, p, rest, _, _, _, _, he, ho⟩ := h
    have hc := he.length_eq
    have hd := ho.length_eq
    simp only [List.length_cons, List.length_append] at hc hd
    have hp := p.contribution_length hs.1
    omega
  · exact Nat.le_of_eq (indirection_equation_length h)

private theorem containment_ground_variant {s : Rule signature}
    (h : groundRule.Renaming s) : s.patterns = [ground] := by
  obtain ⟨f, _, _, _, hp⟩ := h
  have hg : Term.rename f ground = ground := by
    change Term.rename f (Term.agent Kind.e []) = ground
    rw [Term.rename]
    rfl
  simpa only [groundRule, List.map_cons, List.map_nil, hg] using hp

private theorem containment_wire_variant {s : Rule signature}
    (h : wireRule.Renaming s) : ∃ x, s.patterns = [.name x, .name x] := by
  obtain ⟨f, _, _, _, hp⟩ := h
  refine ⟨f 0, ?_⟩
  have hn : Term.rename f (.name (K := signature.Kind) 0) = .name (f 0) := by
    rw [Term.rename]
  simpa only [wireRule, List.map_cons, List.map_nil, hn] using hp

private theorem containment_ground_absent (u : Term signature.Kind) :
    Equation.mk u ground ∉ source₀.equations := by
  intro hm
  rcases List.mem_cons.mp hm with hm | hm
  · change Equation.mk u (.agent Kind.e []) =
      Equation.mk (.agent Kind.a [.name 0]) (.agent Kind.b []) at hm
    rcases (Equation.mk_eq_iff ..).mp hm with ⟨_, hh⟩ | ⟨_, hh⟩
    · cases (Term.agent.inj hh).1
    · cases (Term.agent.inj hh).1
  · have hh := List.mem_singleton.mp hm
    change Equation.mk u (.agent Kind.e []) = Equation.mk (.name 1) (.name 0) at hh
    rcases (Equation.mk_eq_iff ..).mp hh with ⟨_, hn⟩ | ⟨_, hn⟩ <;> cases hn

private theorem containment_active_not_wire (u : Term signature.Kind) (x : Nat) :
    pair₀.equation ≠ Equation.mk u (.name x) := by
  intro he
  change Equation.mk (.agent Kind.a [.name 0]) (.agent Kind.b []) =
    Equation.mk u (.name x) at he
  rcases (Equation.mk_eq_iff ..).mp he with ⟨_, hh⟩ | ⟨hh, _⟩ <;> cases hh

/-- No rule variant can interact into the first source: ground-rule outputs
must contain `e`, and a wire-rule output cannot contain its active equation. -/
theorem no_interaction_source₀ (c : Configuration signature) :
    ¬ Interaction table c source₀ := by
  rintro ⟨r, hr, s, hrs, hs, p, rest, _, _, _, _, _, ho⟩
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hp := containment_ground_variant hrs
    have hl := p.length_eq.trans hs.1.symm
    rw [hp] at hl
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hl
    have hc : p.contribution = [Equation.mk u ground] := by
      simp only [Instance.contribution, hu, hp, List.zipWith_cons_cons,
        List.zipWith_nil_left]
    exact containment_ground_absent u
      (ho.mem_iff.mpr (List.mem_append_left _ (hc ▸ List.mem_cons_self)))
  · obtain ⟨x, hp⟩ := containment_wire_variant hrs
    have ha : s.arity = 2 := hs.1.symm.trans (congrArg List.length hp)
    have hpc : p.contribution.length = 2 := (p.contribution_length hs.1).trans ha
    have hl := ho.length_eq
    change 2 = (p.contribution ++ rest).length at hl
    rw [List.length_append, hpc] at hl
    have hz : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    have hm : pair₀.equation ∈ p.contribution := by
      simpa only [List.append_nil] using ho.mem_iff.mp List.mem_cons_self
    obtain ⟨a, b, hab⟩ : ∃ a b, p.args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two p.args (p.length_eq.trans ha)⟩
    simp only [Instance.contribution, hab, hp, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · exact containment_active_not_wire a x hm
    · exact containment_active_not_wire b x hm

theorem sources_not_alpha : ¬ source₀.Alpha source₁ := by
  intro h
  have hl := alpha_equation_length h
  change 2 = 1 at hl
  omega

/-- The peak has no strict predecessor even after arbitrary alpha conversion. -/
theorem no_common_predecessor :
    ¬ ∃ c, AlphaStep table c source₀ ∧ AlphaStep table c source₁ := by
  rintro ⟨c, h₀, h₁⟩
  obtain ⟨a, hca, ha⟩ := AlphaStep.target_iff.mp h₀
  obtain ⟨b, hcb, hb⟩ := AlphaStep.target_iff.mp h₁
  have hi : Indirection a source₀ := ha.resolve_left (no_interaction_source₀ a)
  have hla := indirection_equation_length hi
  have hlb := step_equation_bound hb
  have hea := alpha_equation_length hca
  have heb := alpha_equation_length hcb
  change a.equations.length = 2 + 1 at hla
  change b.equations.length ≤ 1 + 1 at hlb
  omega

theorem no_literal_common_predecessor :
    ¬ ∃ c, Step table c source₀ ∧ Step table c source₁ := by
  rintro ⟨c, h₀, h₁⟩
  exact no_common_predecessor
    ⟨c, ⟨c, source₀, .refl _, h₀, .refl _⟩, ⟨c, source₁, .refl _, h₁, .refl _⟩⟩

/-- The reversible table fails the strict upward diamond on alpha classes. -/
theorem not_alphaStronglyUpwardConfluent : ¬ AlphaStronglyUpwardConfluent table := by
  intro h
  exact no_common_predecessor (h source₀ source₁ target
    ⟨source₀, target, .refl _, .inl interactions.1, .refl _⟩
    ⟨source₁, target, .refl _, .inl interactions.2, .refl _⟩)

theorem not_stronglyUpwardConfluent : ¬ StronglyUpwardConfluent table :=
  fun h => not_alphaStronglyUpwardConfluent h.alpha

/-- In particular, the missing one-sided containment obligation is false for
a well-formed table satisfying W3's literal reversibility predicate. -/
theorem not_oneSidedOverlapClosure : ¬ OneSidedOverlapClosure table := by
  intro h
  exact no_common_predecessor (h groundRule wireRule
    ⟨groundRule, by simp [table], identity_variant _⟩
    ⟨wireRule, by simp [table], identity_variant _⟩
    groundRule_wf wireRule_wf pair₀ pair₁ fresh.1 fresh.2
    [.name 1] [shared] [] [extra] []
    (List.Perm.of_eq contributions.1) (List.Perm.of_eq contributions.2)
    (by simp) (.inl ⟨rfl, by simp⟩) wellFormed.1 wellFormed.2.1 wellFormed.2.2
    sources_not_alpha)

theorem not_properOverlapClosure : ¬ ProperOverlapClosure table :=
  fun h => not_oneSidedOverlapClosure h.2

/-- A concrete refutation of reversible implies strict strong upward confluence
under the explicit textual and alpha-class definitions used in this library. -/
theorem proposition6_counterexample :
    (∀ r ∈ table, r.WF) ∧ Reversible table ∧ ¬ AlphaStronglyUpwardConfluent table :=
  ⟨table_wf, reversible, not_alphaStronglyUpwardConfluent⟩

end Repair.Containment
end TreeCalculus.Ix.Rev.Sal
