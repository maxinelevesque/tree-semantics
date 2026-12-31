/-
# A strict compound obstruction under W3's fixed-free-name alpha

This completes the compound example for one formal reading of [Sal18,
Proposition 6], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The reading is strict one-step
Definition 2 over the textual calculus, counting each indirection as a
step, and fixing once-occurring names under alpha conversion.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] does not specify equation orientation.

**`Repair.Compound.no_common_predecessor`** excludes strict predecessors
of the two-sided peak for `a[f(x)] ⋈ a[f(x)]`, on W3's alpha classes.
No interaction enters either source: its active equation has `a` roots,
whereas every complete rule contribution has an `f` root in each equation.
The Boolean invariant of `Repair.Model` separates indirection predecessors
only with free labels `10` and `11` fixed.
**`not_twoSidedOverlapClosure`** refutes that strict closing obligation;
**`proposition6_counterexample`** records the resulting well-formed,
reversible table and failure of the strict alpha-class diamond.
`IxRevSalRepairCompoundPlus` checks that `(0 1)(10 11)` identifies the
sources under free-name renaming and supplies a strict predecessor there.
It also closes the peak under `→+` with free labels fixed.
The containment peak likewise closes under `→+`, as checked in
`IxRevSalRepairContainmentPlus`. These are one interaction followed by
indirections, so the strict obstructions do not apply to those closing arms.

Not proved here. No convention-independent compound counterexample or
failure of arbitrary-length upward confluence is claimed. Whether
Proposition 6 holds for nets or under `→+` remains open in this development.
No sufficient replacement criterion or general aligned classification is
proved. The case-2 inference gap in the paper's proof remains.
-/
import TreeCalculus.IxRevSalRepairCompound
import TreeCalculus.IxRevSalRepairModel
import TreeCalculus.IxRevSalRepairConnected

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Compound

private theorem compound_counter_variant {s : Rule signature}
    (h : (rule 0).Renaming s) : ∃ x, s.patterns = [bud x, bud x] := by
  obtain ⟨f, _, _, _, hp⟩ := h
  have hb : Term.rename f (bud 0) = bud (f 0) := by
    change Term.rename f (.agent Kind.f [.name 0]) = _
    rw [Term.rename]
    change Term.agent Kind.f [Term.rename f (.name 0)] = bud (f 0)
    rw [Term.rename]
    rfl
  refine ⟨f 0, ?_⟩
  simpa only [rule, List.map_cons, List.map_nil, hb] using hp

private theorem compound_counter_active_absent (u v t : Term signature.Kind) (x : Nat) :
    active u v ≠ Equation.mk t (bud x) := by
  intro h
  change Equation.mk (.agent Kind.a [u]) (.agent Kind.a [v]) =
    Equation.mk t (.agent Kind.f [.name x]) at h
  rcases (Equation.mk_eq_iff ..).mp h with ⟨_, hh⟩ | ⟨hh, _⟩ <;>
    cases (Term.agent.inj hh).1

private theorem compound_counter_no_interaction (b c : Configuration signature)
    (hlen : c.equations.length = 2) (u v : Term signature.Kind)
    (hm : active u v ∈ c.equations) : ¬ Interaction [rule 0] b c := by
  rintro ⟨r, hr, s, hrs, hs, p, rest, _, _, _, _, _, ho⟩
  have hr' : r = rule 0 := List.mem_singleton.mp hr
  subst r
  obtain ⟨x, hp⟩ := compound_counter_variant hrs
  have ha : s.arity = 2 := hs.1.symm.trans (congrArg List.length hp)
  have hc : p.contribution.length = 2 := (p.contribution_length hs.1).trans ha
  have hl := ho.length_eq
  rw [hlen, List.length_append, hc] at hl
  have hz : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst rest
  have hm' : active u v ∈ p.contribution := by
    simpa only [List.append_nil] using ho.mem_iff.mp hm
  obtain ⟨a, d, had⟩ : ∃ a d, p.args = [a, d] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args (p.length_eq.trans ha)⟩
  simp only [Instance.contribution, had, hp, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with hm' | hm'
  · exact compound_counter_active_absent u v a x hm'
  · exact compound_counter_active_absent u v d x hm'

theorem no_interaction_source₀ (b : Configuration signature) :
    ¬ Interaction [rule 0] b source₀ :=
  compound_counter_no_interaction b source₀ rfl (bud 1) (.name 10) List.mem_cons_self

theorem no_interaction_source₁ (b : Configuration signature) :
    ¬ Interaction [rule 0] b source₁ :=
  compound_counter_no_interaction b source₁ rfl (bud 0) (.name 11) List.mem_cons_self

/-- The two agent kinds receive different constants; auxiliary terms are ignored. -/
def paint : Kind → Bool
  | .a => false
  | .f => true

/-- In particular `10` is false and `11` is true. -/
def environment (n : Nat) : Bool := decide (n = 11)

theorem source₀_realizes : Model.Realizes paint environment source₀ := by
  refine ⟨environment, fun _ _ => rfl, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · change false = false
    rfl
  · have he' := List.mem_singleton.mp he
    subst e
    change environment 11 = true
    rfl

private theorem compound_counter_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

theorem source₁_free_ten : source₁.Free 10 := by
  change 0 + (pair₁.equation.count 10 + (leftRest.count 10 + 0)) = 1
  rw [Instance.equation_count]
  simp [pair₁, leftRest, compound_counter_count_mk, bud_names, Term.names]

theorem source₁_not_realizes : ¬ Model.Realizes paint environment source₁ := by
  rintro ⟨ρ, hρ, hs⟩
  have hf : ρ 10 = false := hρ 10 source₁_free_ten
  have hg : ρ 10 = true := hs leftRest (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hf] at hg
  cases hg

theorem sources_not_alpha : ¬ source₀.Alpha source₁ :=
  fun h => source₁_not_realizes ((Model.realizes_alpha h).mp source₀_realizes)

/-- Interactions are impossible into either source. Indirection and W3's alpha
preserve an equation-solution property with free labels `10` and `11` fixed. -/
theorem no_common_predecessor :
    ¬ ∃ b, AlphaStep [rule 0] b source₀ ∧ AlphaStep [rule 0] b source₁ := by
  rintro ⟨b, h₀, h₁⟩
  obtain ⟨a, hba, ha⟩ := AlphaStep.target_iff.mp h₀
  obtain ⟨c, hbc, hc⟩ := AlphaStep.target_iff.mp h₁
  have hi₀ : Indirection a source₀ := ha.resolve_left (no_interaction_source₀ a)
  have hi₁ : Indirection c source₁ := hc.resolve_left (no_interaction_source₁ c)
  have har : Model.Realizes paint environment a :=
    (Model.realizes_indirection hi₀).mpr source₀_realizes
  have hbr : Model.Realizes paint environment b := (Model.realizes_alpha hba).mpr har
  have hcr : Model.Realizes paint environment c := (Model.realizes_alpha hbc).mp hbr
  exact source₁_not_realizes ((Model.realizes_indirection hi₁).mp hcr)

theorem no_literal_common_predecessor :
    ¬ ∃ b, Step [rule 0] b source₀ ∧ Step [rule 0] b source₁ := by
  rintro ⟨b, h₀, h₁⟩
  exact no_common_predecessor
    ⟨b, ⟨b, source₀, .refl _, h₀, .refl _⟩, ⟨b, source₁, .refl _, h₁, .refl _⟩⟩

theorem not_alphaStronglyUpwardConfluent : ¬ AlphaStronglyUpwardConfluent [rule 0] := by
  intro h
  exact no_common_predecessor (h source₀ source₁ target
    ⟨source₀, target, .refl _, .inl interactions.1, .refl _⟩
    ⟨source₁, target, .refl _, .inl interactions.2, .refl _⟩)

theorem not_stronglyUpwardConfluent : ¬ StronglyUpwardConfluent [rule 0] :=
  fun h => not_alphaStronglyUpwardConfluent h.alpha

/-- Under W3's fixed-free-name alpha, compound crossed patterns refute the
two-sided strict obligation, with one distinct introduced name per variant. -/
theorem not_twoSidedOverlapClosure : ¬ TwoSidedOverlapClosure [rule 0] := by
  intro h
  exact no_common_predecessor (h (rule 0) (rule 1)
    ⟨rule 0, by simp, variant 0⟩ ⟨rule 0, by simp, variant 1⟩
    (rule_wf 0) (rule_wf 1) pair₀ pair₁ fresh.1 fresh.2
    [] [shared] [leftRest] [rightRest] []
    (List.Perm.of_eq contributions.1) (List.Perm.of_eq contributions.2)
    (by simp) (by simp) (by simp) wellFormed.1 wellFormed.2.1 wellFormed.2.2
    sources_not_alpha)

theorem not_properOverlapClosure : ¬ ProperOverlapClosure [rule 0] :=
  fun h => not_twoSidedOverlapClosure h.1

/-- A well-formed connected reversible table failing the strict textual
upward diamond under W3's alpha convention fixing once-occurring names. -/
theorem proposition6_counterexample : (rule 0).WF ∧ Reversible [rule 0] ∧
    ¬ AlphaStronglyUpwardConfluent [rule 0] :=
  ⟨rule_wf 0, reversible, not_alphaStronglyUpwardConfluent⟩

end Repair.Compound
end TreeCalculus.Ix.Rev.Sal
