/-
# An indirection invariant with fixed free labels

This supplies a semantic obstruction for our analysis of the compound
proper-overlap case of [Sal18, Proposition 6], A. Salikhmetov,
arXiv:1806.07275v4, https://arxiv.org/html/1806.07275v4 .
The calculus and proposed confluence statement are Salikhmetov's; the
Boolean interpretation used here is ours.

**`Repair.Model.Realizes`** asks for an assignment satisfying every
equation and agreeing with a prescribed environment on free names.
Agents denote constants determined by their kind. This deliberately small
interpretation suffices to distinguish some compound overlaps.
**`realizes_alpha`** proves invariance under configuration alpha equivalence.
**`realizes_indirection`** proves invariance in both directions under one
strict indirection, including indirections acting in the interface.

Not proved here. Interaction does not in general preserve this predicate.
This module alone gives neither a confluence theorem nor a counterexample;
the compound peak and its obstruction are supplied in subsequent modules.
-/
import TreeCalculus.IxRevSal

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Model

/-- Names receive Boolean values; an agent denotes its kind's constant. -/
def value (paint : K → Bool) (ρ : Nat → Bool) : Term K → Bool
  | .name n => ρ n
  | .agent k _ => paint k

/-- Equality of interpreted terms is independent of equation orientation. -/
def Holds (paint : K → Bool) (ρ : Nat → Bool) : Equation K → Prop :=
  Quotient.lift (fun p => value paint ρ p.1 = value paint ρ p.2) (by
    intro p q h
    apply propext
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, eq_comm])

/-- A solution of the equations, with every free external label fixed. -/
def Realizes (paint : S.Kind → Bool) (env : Nat → Bool)
    (c : Configuration S) : Prop :=
  ∃ ρ : Nat → Bool, (∀ n, c.Free n → ρ n = env n) ∧
    ∀ e ∈ c.equations, Holds paint ρ e

private theorem model_value_rename (paint : K → Bool) (ρ : Nat → Bool)
    (f : Nat → Nat) (t : Term K) :
    value paint ρ (t.rename f) = value paint (fun n => ρ (f n)) t := by
  cases t <;> simp only [Term.rename, value]

private theorem model_holds_rename (paint : K → Bool) (ρ : Nat → Bool)
    (f : Nat → Nat) (e : Equation K) :
    Holds paint ρ (e.rename f) ↔ Holds paint (fun n => ρ (f n)) e := by
  induction e using Quotient.inductionOn with
  | _ ab =>
    change (value paint ρ (ab.1.rename f) = value paint ρ (ab.2.rename f)) ↔ _
    rw [model_value_rename, model_value_rename]
    rfl

private theorem model_value_subst (paint : K → Bool) (ρ : Nat → Bool)
    (x : Nat) (u t : Term K) :
    value paint ρ (Term.subst x u t) =
      value paint (fun n => if n = x then value paint ρ u else ρ n) t := by
  cases t with
  | name n =>
    by_cases hn : n = x <;> simp [Term.subst, value, hn]
  | agent k ts => simp only [Term.subst_agent, value]

private theorem model_holds_subst (paint : K → Bool) (ρ : Nat → Bool)
    (x : Nat) (u : Term K) (e : Equation K) :
    Holds paint ρ (Equation.subst x u e) ↔
      Holds paint (fun n => if n = x then value paint ρ u else ρ n) e := by
  induction e using Quotient.inductionOn with
  | _ ab =>
    change (value paint ρ (Term.subst x u ab.1) =
      value paint ρ (Term.subst x u ab.2)) ↔ _
    rw [model_value_subst, model_value_subst]
    rfl

/-- Solutions with prescribed free labels are invariant under alpha conversion. -/
theorem realizes_alpha {paint : S.Kind → Bool} {env : Nat → Bool}
    {c d : Configuration S} (h : c.Alpha d) :
    Realizes paint env c ↔ Realizes paint env d := by
  have forward : ∀ {c d : Configuration S}, c.Alpha d →
      Realizes paint env c → Realizes paint env d := by
    intro c d h hr
    obtain ⟨π, hf, he⟩ := h
    obtain ⟨ρ, hρ, hs⟩ := hr
    have hα : c.Alpha d := ⟨π, hf, he⟩
    refine ⟨fun n => ρ (π.invFun n), ?_, ?_⟩
    · intro n hn
      have hn' : c.Free n := (hα.free_iff n).mpr hn
      have hi : π.invFun n = n :=
        (congrArg π.invFun (hf n hn')).symm.trans (π.left_inv n)
      change ρ (π.invFun n) = env n
      rw [hi]
      exact hρ n hn'
    · intro e hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (he.2.mem_iff.mpr hm)
      apply (model_holds_rename paint _ π.toFun a).mpr
      have hi : (fun n => ρ (π.invFun (π.toFun n))) = ρ :=
        funext (fun n => congrArg ρ (π.left_inv n))
      rw [hi]
      exact hs a ha
  exact ⟨forward h, forward h.symm⟩

/-- Eliminating a bound name preserves exactly the solutions on free labels. -/
theorem realizes_indirection {paint : S.Kind → Bool} {env : Nat → Bool}
    {c d : Configuration S} (h : Indirection c d) :
    Realizes paint env c ↔ Realizes paint env d := by
  have hfree := h.free_iff
  obtain ⟨x, u, rest, hxu, _, _, _, he, hi, ho⟩ := h
  constructor
  · rintro ⟨ρ, hρ, hs⟩
    have hb : ρ x = value paint ρ u :=
      hs _ (he.mem_iff.mpr List.mem_cons_self)
    have hu : (fun n => if n = x then value paint ρ u else ρ n) = ρ := by
      funext n
      by_cases hn : n = x
      · subst n
        simpa only [ite_true] using hb.symm
      · simp only [hn, ite_false]
    refine ⟨ρ, fun n hn => hρ n ((hfree n).mpr hn), ?_⟩
    intro e hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (ho.mem_iff.mp hm)
    apply (model_holds_subst paint ρ x u a).mpr
    rw [hu]
    exact hs a (he.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  · rintro ⟨ρ, hρ, hs⟩
    let σ : Nat → Bool := fun n => if n = x then value paint ρ u else ρ n
    have hu : value paint σ u = value paint ρ u := by
      cases u with
      | name n =>
        have hn : n ≠ x := by
          intro hn
          exact hxu (by simp [Term.names, hn])
        simp only [value, σ, hn, ite_false]
      | agent k ts => rfl
    have hx : ¬ c.Free x := by
      have hdx : d.count x = 0 := by
        have hm := Configuration.subst_count_self x u (Configuration.mk c.interface rest) hxu
        exact (Configuration.Equiv.count ⟨hi, ho⟩ x).trans hm
      intro hn
      have hd : d.Free x := (hfree x).mp hn
      change d.count x = 1 at hd
      omega
    refine ⟨σ, ?_, ?_⟩
    · intro n hn
      have hnx : n ≠ x := fun hh => hx (hh ▸ hn)
      change (if n = x then value paint ρ u else ρ n) = env n
      rw [ite_eq_right (by exact hnx)]
      exact hρ n ((hfree n).mp hn)
    · intro e hm
      rcases List.mem_cons.mp (he.mem_iff.mp hm) with rfl | hm
      · change σ x = value paint σ u
        simp only [σ, ite_true, hu]
      · exact (model_holds_subst paint ρ x u e).mp
          (hs _ (ho.mem_iff.mpr (List.mem_map.mpr ⟨e, hm, rfl⟩)))

end Repair.Model
end TreeCalculus.Ix.Rev.Sal
