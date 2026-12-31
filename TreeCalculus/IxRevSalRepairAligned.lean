/-
# Aligned overlaps are excluded for connected rules of total arity two

This is a positive fragment of our explicit-variant analysis of the gap in
one inference of [Sal18, Proposition 6], A. Salikhmetov,
arXiv:1806.07275v4, https://arxiv.org/html/1806.07275v4 .
The rule notions are Salikhmetov's; the saturation argument is ours.

**`Repair.Aligned.two_patterns_bridge`** proves that the two patterns of a
connected, well-formed rule of total arity two share an internal name.
**`no_aligned_of_arity_two`** excludes an aligned equation when that rule
has a nonempty exclusive remainder in a linear common target. An aligned
pattern would make the bridging name common to both variants; saturation
would then exclude it from the remainder, although every contribution
equation contains it. **`shared_crossed_of_arity_two`** consequently shows
that every shared equation is crossed in this fragment. Patterns may
contain arbitrary agents; introduced-name supports need not be disjoint.

Not proved here. The aligned case for larger arities, including rules whose
pattern support graph is connected without one common name, remains open.
Crossed does not imply a strict diamond: the compound example in
`IxRevSalRepairCounterexample` refutes that implication even at arity two.
No repaired sufficient condition for the full strict confluence target is
established here.
-/
import TreeCalculus.IxRevSalRepairOverlap
import TreeCalculus.IxRevSalRepairConnected

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Aligned

private theorem aligned_le_sum (ns : List Nat) (n : Nat) (hn : n ∈ ns) :
    n ≤ ns.sum := by
  induction ns with
  | nil => cases hn
  | cons a ns ih =>
    simp only [List.mem_cons] at hn
    simp only [List.sum_cons]
    rcases hn with rfl | hn
    · omega
    · have hh := ih hn
      omega

private theorem aligned_two_disconnected {r : Rule S} (ha : r.arity = 2)
    {v w : Term S.Kind} (hp : r.patterns = [v, w])
    (hd : ∀ n, n ∈ v.names → n ∈ w.names → False) : r.Disconnected := by
  let x := r.names.sum + 1
  let y := x + 1
  have hxy : x ≠ y := by dsimp [x, y]; omega
  have hf : ∀ n ∈ r.names, n ≠ x ∧ n ≠ y := by
    intro n hn
    have hl := aligned_le_sum r.names n hn
    dsimp [x, y]
    constructor <;> omega
  let p : Instance r := ⟨[.name x, .name y], ha.symm⟩
  have hpf : p.Fresh := by
    intro n hn hm
    have hm' : n = x ∨ n = y := by
      simpa only [p, List.flatMap_cons, List.flatMap_nil, Term.names,
        List.append_nil, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] using hm
    rcases hm' with hm' | hm'
    · exact (hf n hn).1 hm'
    · exact (hf n hn).2 hm'
  refine ⟨p, ⟨[x, y], by simp [hxy], rfl⟩, hpf,
    [Equation.mk (.name x) v], [Equation.mk (.name y) w], ?_,
    by simp, by simp, ?_⟩
  · change (List.zipWith Equation.mk [.name x, .name y] r.patterns).Perm _
    rw [hp]
    exact .refl _
  · intro n hn hm
    obtain ⟨e, he, hn⟩ := hn
    obtain ⟨d, hd', hm⟩ := hm
    have he' := List.mem_singleton.mp he
    have hd'' := List.mem_singleton.mp hd'
    rw [he', Equation.occurs_mk] at hn
    rw [hd'', Equation.occurs_mk] at hm
    have hn' : n = x ∨ n ∈ v.names := by
      simpa only [Term.names, List.mem_singleton] using hn
    have hm' : n = y ∨ n ∈ w.names := by
      simpa only [Term.names, List.mem_singleton] using hm
    rcases hn' with hn' | hn'
    · subst n
      rcases hm' with hm' | hm'
      · exact hxy hm'
      · have hmem : x ∈ r.names := List.mem_flatMap.mpr
          ⟨w, by simp [hp], hm'⟩
        exact (hf x hmem).1 rfl
    · rcases hm' with hm' | hm'
      · subst n
        have hmem : y ∈ r.names := List.mem_flatMap.mpr
          ⟨v, by simp [hp], hn'⟩
        exact (hf y hmem).2 rfl
      · exact hd n hn' hm'

/-- With exactly two patterns, connectedness requires an internal wire
joining them; fresh distinct boundary names cannot supply that connection. -/
theorem two_patterns_bridge {r : Rule S} (hr : r.WF) (hc : r.Connected)
    (ha : r.arity = 2) : ∃ n, ∀ v ∈ r.patterns, n ∈ v.names := by
  obtain ⟨v, w, hp⟩ : ∃ v w, r.patterns = [v, w] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two r.patterns (hr.1.trans ha)⟩
  by_cases hn : ∃ n, n ∈ v.names ∧ n ∈ w.names
  · obtain ⟨n, hv, hw⟩ := hn
    refine ⟨n, ?_⟩
    intro t ht
    simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hv
    · exact hw
  · exact (hc (aligned_two_disconnected ha hp
      (fun n hv hw => hn ⟨n, hv, hw⟩))).elim

private theorem aligned_zip_occurs (n : Nat) (as bs : List (Term K))
    (hb : ∀ v ∈ bs, n ∈ v.names) {e : Equation K}
    (he : e ∈ List.zipWith Equation.mk as bs) : e.Occurs n := by
  induction as generalizing bs with
  | nil => cases he
  | cons a as ih =>
    cases bs with
    | nil => cases he
    | cons b bs =>
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact (Equation.occurs_mk ..).mpr (.inr (hb b List.mem_cons_self))
      · exact ih bs (fun v hv => hb v (List.mem_cons_of_mem _ hv)) he

/-- An aligned shared pattern is impossible in this fragment. The bridging
name would be saturated in the shared part and still occur in the remainder. -/
theorem no_aligned_of_arity_two {r s : Rule S} (hr : r.WF) (hs : s.WF)
    (hconn : r.Connected) (ha : r.arity = 2) (p : Instance r) (q : Instance s)
    (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left))
    (hq : q.contribution.Perm (shared ++ right)) (hl : left ≠ [])
    (hc : (Configuration.mk f (shared ++ left ++ right ++ rest)).WF)
    {e : Equation S.Kind} (he : Overlap.Aligned p q e) : False := by
  obtain ⟨n, hn⟩ := two_patterns_bridge hr hconn ha
  obtain ⟨a, v, _, _, hvr, hvs, _⟩ := he
  have hnr : n ∈ r.names := List.mem_flatMap.mpr ⟨v, hvr, hn v hvr⟩
  have hns : n ∈ s.names := List.mem_flatMap.mpr ⟨v, hvs, hn v hvr⟩
  have hz := (Overlap.common_introduced_saturation hr hs p q f shared left right rest
    hp hq hc hnr hns).2.1
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil left hl
  have hdp : d ∈ p.contribution := hp.mem_iff.mpr (List.mem_append_right _ hd)
  have hdn : d.Occurs n := aligned_zip_occurs n p.args r.patterns hn hdp
  have hpos := (Equation.occurs_iff_count_pos d n).mp hdn
  have hbound := aligned_le_sum (left.map (Equation.count n)) (d.count n)
    (List.mem_map.mpr ⟨d, hd, rfl⟩)
  omega

/-- Every shared equation is crossed when one properly overlapping connected
rule has total arity two. Its patterns may be compound. -/
theorem shared_crossed_of_arity_two {r s : Rule S} (hr : r.WF) (hs : s.WF)
    (hconn : r.Connected) (ha : r.arity = 2) (p : Instance r) (q : Instance s)
    (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left))
    (hq : q.contribution.Perm (shared ++ right)) (hl : left ≠ [])
    (hc : (Configuration.mk f (shared ++ left ++ right ++ rest)).WF)
    {e : Equation S.Kind} (he : e ∈ shared) : Overlap.Crossed p q e := by
  rcases Overlap.shared_equation_cases p q
    (hp.mem_iff.mpr (List.mem_append_left _ he))
    (hq.mem_iff.mpr (List.mem_append_left _ he)) with h | h
  · exact (no_aligned_of_arity_two hr hs hconn ha p q f shared left right rest
      hp hq hl hc h).elim
  · exact h

end Repair.Aligned
end TreeCalculus.Ix.Rev.Sal
