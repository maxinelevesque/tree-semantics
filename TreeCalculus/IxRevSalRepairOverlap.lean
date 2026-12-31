/-
# Shared equations and introduced-name saturation

This is part of our repair of one inference in the proper-overlap argument
of [Sal18, Proposition 6], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The calculus and the confluence target
are Salikhmetov's; the explicit-variant analysis here is ours.

**`Repair.Overlap.shared_equation_cases`** classifies a shared equation as
aligned (the actual terms and patterns agree separately) or crossed (each
actual term is the other variant's pattern). **`crossed_support`** proves
that a crossed equation contains only introduced names, with disjoint
supports on its two sides. The sides are whole patterns, not necessarily
single names. **`aligned_support`** separates common internal pattern names
from actual names, which avoid both variants' internal names.

**`introduced_saturation`** derives contextual freshness from the target's
linear name bound. **`common_introduced_saturation`** shows that a name
introduced by both variants occurs twice in their shared contribution and
nowhere in either exclusive remainder or the surrounding configuration.
Lists retain equation multiplicities throughout.
The common reduct's linearity enforces these facts without a global
freshness assumption between independently chosen variants.

Not proved here. This module does not use connectedness to classify whole
overlaps, or establish a general bridge from literal no-clash to independently
fresh variants. The shared-equation classification is not a confluence theorem.
The later repair modules exclude aligned overlaps at arity two and give
counterexamples to the strict closing obligation for compound crossed patterns
and one-sided containment. No sufficient replacement criterion, Propositions
4–5, or arbitrary-length upward-confluence result is established here.
-/
import TreeCalculus.IxRevSal

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Overlap

private theorem overlap_mem_zip {as bs : List (Term K)} {e : Equation K}
    (h : e ∈ List.zipWith Equation.mk as bs) :
    ∃ a ∈ as, ∃ b ∈ bs, e = Equation.mk a b := by
  induction as generalizing bs with
  | nil => cases h
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, h⟩
      · obtain ⟨u, hu, v, hv, he⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, he⟩

private theorem overlap_pattern_mem {r : Rule S} {v : Term S.Kind}
    (hv : v ∈ r.patterns) {n : Nat} (hn : n ∈ v.names) : n ∈ r.names :=
  List.mem_flatMap.mpr ⟨v, hv, hn⟩

private theorem overlap_actual_mem {r : Rule S} {p : Instance r}
    {a : Term S.Kind} (ha : a ∈ p.args) {n : Nat} (hn : n ∈ a.names) :
    n ∈ p.args.flatMap Term.names := List.mem_flatMap.mpr ⟨a, ha, hn⟩

/-- A shared occurrence with equal patterns and equal actual terms. -/
def Aligned {r s : Rule S} (p : Instance r) (q : Instance s)
    (e : Equation S.Kind) : Prop :=
  ∃ a v, a ∈ p.args ∧ a ∈ q.args ∧ v ∈ r.patterns ∧ v ∈ s.patterns ∧
    e = Equation.mk a v

/-- A shared occurrence in which each actual term is the other's pattern. -/
def Crossed {r s : Rule S} (p : Instance r) (q : Instance s)
    (e : Equation S.Kind) : Prop :=
  ∃ v w, v ∈ r.patterns ∧ w ∈ s.patterns ∧ w ∈ p.args ∧ v ∈ q.args ∧
    e = Equation.mk v w

/-- Equation symmetry gives precisely the aligned and crossed alternatives.
This is an occurrence-level classification, without connectedness premises. -/
theorem shared_equation_cases {r s : Rule S} (p : Instance r) (q : Instance s)
    {e : Equation S.Kind} (hp : e ∈ p.contribution) (hq : e ∈ q.contribution) :
    Aligned p q e ∨ Crossed p q e := by
  obtain ⟨a, ha, v, hv, he⟩ := overlap_mem_zip hp
  obtain ⟨b, hb, w, hw, hf⟩ := overlap_mem_zip hq
  rcases (Equation.mk_eq_iff ..).mp (he.symm.trans hf) with ⟨hab, hvw⟩ | ⟨haw, hvb⟩
  · exact .inl ⟨a, v, ha, hab.symm ▸ hb, hv, hvw.symm ▸ hw, he⟩
  · exact .inr ⟨v, w, hv, hw, haw ▸ ha, hvb.symm ▸ hb,
      he.trans ((congrArg (fun t => Equation.mk t v) haw).trans (Equation.mk_comm w v))⟩

/-- Freshness keeps the two introduced pattern supports apart in a crossed
equation, and every name in that equation belongs to one of those supports. -/
theorem crossed_support {r s : Rule S} {p : Instance r} {q : Instance s}
    (hp : p.Fresh) (hq : q.Fresh) {e : Equation S.Kind} (he : Crossed p q e) :
    ∃ v w, e = Equation.mk v w ∧
      (∀ n ∈ v.names, n ∈ r.names ∧ n ∉ s.names) ∧
      (∀ n ∈ w.names, n ∈ s.names ∧ n ∉ r.names) ∧
      (∀ n, e.Occurs n → n ∈ r.names ∨ n ∈ s.names) := by
  obtain ⟨v, w, hv, hw, ha, hb, he⟩ := he
  refine ⟨v, w, he, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨overlap_pattern_mem hv hn, fun hs => hq n hs (overlap_actual_mem hb hn)⟩
  · intro n hn
    exact ⟨overlap_pattern_mem hw hn, fun hr => hp n hr (overlap_actual_mem ha hn)⟩
  · intro n hn
    rw [he, Equation.occurs_mk] at hn
    rcases hn with hn | hn
    · exact .inl (overlap_pattern_mem hv hn)
    · exact .inr (overlap_pattern_mem hw hn)

/-- In an aligned equation the pattern names are introduced by both variants,
while names in the actual term are introduced by neither variant. -/
theorem aligned_support {r s : Rule S} {p : Instance r} {q : Instance s}
    (hp : p.Fresh) (hq : q.Fresh) {e : Equation S.Kind} (he : Aligned p q e) :
    ∃ a v, e = Equation.mk a v ∧
      (∀ n ∈ v.names, n ∈ r.names ∧ n ∈ s.names) ∧
      (∀ n ∈ a.names, n ∉ r.names ∧ n ∉ s.names) := by
  obtain ⟨a, v, ha, hb, hv, hw, he⟩ := he
  refine ⟨a, v, he, ?_, ?_⟩
  · intro n hn
    exact ⟨overlap_pattern_mem hv hn, overlap_pattern_mem hw hn⟩
  · intro n hn
    exact ⟨fun hr => hp n hr (overlap_actual_mem ha hn),
      fun hs => hq n hs (overlap_actual_mem hb hn)⟩

/-- All occurrences of an introduced name are supplied by the contribution;
the target's bound excludes it from the interface, active pair and rest. -/
theorem introduced_saturation {r : Rule S} (hr : r.WF) (p : Instance r)
    (f : List (Term S.Kind)) (rest : List (Equation S.Kind))
    (hc : (Configuration.mk f (p.contribution ++ rest)).WF)
    {n : Nat} (hn : n ∈ r.names) :
    (p.contribution.map (Equation.count n)).sum = 2 ∧
      (f.flatMap Term.names).count n = 0 ∧ p.equation.count n = 0 ∧
      (rest.map (Equation.count n)).sum = 0 := by
  have hp := List.count_pos_iff.mpr hn
  have hrn : r.names.count n = 2 := by
    rcases hr.2.2 n with hz | ht
    · omega
    · exact ht
  have hb := hc.2.2 n
  change (f.flatMap Term.names).count n +
    ((p.contribution ++ rest).map (Equation.count n)).sum ≤ 2 at hb
  rw [List.map_append, List.sum_append, p.contribution_count hr.1, hrn] at hb
  have he := p.contribution_count hr.1 n
  rw [hrn] at he
  omega

/-- If both variants introduce a name, both occurrences lie in the shared
part. Exclusive remainders and the surrounding configuration contain none. -/
theorem common_introduced_saturation {r s : Rule S} (hr : r.WF) (hs : s.WF)
    (p : Instance r) (q : Instance s)
    (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left))
    (hq : q.contribution.Perm (shared ++ right))
    (hc : (Configuration.mk f (shared ++ left ++ right ++ rest)).WF)
    {n : Nat} (hnr : n ∈ r.names) (hns : n ∈ s.names) :
    (shared.map (Equation.count n)).sum = 2 ∧
      (left.map (Equation.count n)).sum = 0 ∧
      (right.map (Equation.count n)).sum = 0 ∧
      (f.flatMap Term.names).count n = 0 ∧
      (rest.map (Equation.count n)).sum = 0 := by
  have hpr := List.count_pos_iff.mpr hnr
  have hps := List.count_pos_iff.mpr hns
  have hrn : r.names.count n = 2 := by
    rcases hr.2.2 n with hz | ht
    · omega
    · exact ht
  have hsn : s.names.count n = 2 := by
    rcases hs.2.2 n with hz | ht
    · omega
    · exact ht
  have hp' := (hp.map (Equation.count n)).sum_nat
  have hq' := (hq.map (Equation.count n)).sum_nat
  rw [p.contribution_count hr.1, hrn, List.map_append, List.sum_append] at hp'
  rw [q.contribution_count hs.1, hsn, List.map_append, List.sum_append] at hq'
  have hb := hc.2.2 n
  change (f.flatMap Term.names).count n +
    ((shared ++ left ++ right ++ rest).map (Equation.count n)).sum ≤ 2 at hb
  simp only [List.map_append, List.sum_append] at hb
  omega

end Repair.Overlap
end TreeCalculus.Ix.Rev.Sal
