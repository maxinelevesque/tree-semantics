/-
# Indirection preserves external names

**`Indirection.free_iff`** proves that indirection preserves each free label,
including substitutions into the interface [Sal18, section 2]. Together
with the interaction count this gives **`Step.free_iff`**.
**`Step.alpha_compatible`** transports an actual step to any alpha-equivalent
source, producing an actual step and an alpha-equivalent target. Thus the
alpha-class reduction has compatible representatives, rather than relying
only on its existential definition.

Not proved here. The upward diamonds of Propositions 1–2, the interaction
obstructions of Propositions 4–5, and the main theorem are not established.
-/
import TreeCalculus.IxRevSalCount

namespace TreeCalculus.Ix.Rev.Sal

private theorem sum_affine (ts : List A) (a b c : A → Nat) (k : Nat)
    (h : ∀ t ∈ ts, a t = b t + c t * k) :
    (ts.map a).sum = (ts.map b).sum + (ts.map c).sum * k := by
  induction ts with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), Nat.add_mul]
    omega

private theorem sum_zero (ts : List A) (a : A → Nat) (h : ∀ t ∈ ts, a t = 0) :
    (ts.map a).sum = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private theorem names_count_sum (ts : List (Term K)) (n : Nat) :
    (ts.flatMap Term.names).count n = (ts.map (fun t => t.names.count n)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.count_append,
      List.map_cons, List.sum_cons, ih]

namespace Term

/-- Eliminating a name leaves no occurrences of it, under the occurs check. -/
theorem subst_count_self (x : Nat) (u t : Term K) (hx : x ∉ u.names) :
    (subst x u t).names.count x = 0 := by
  cases t with
  | name n =>
    by_cases hn : n = x
    · simp only [subst, hn, ite_true]
      exact List.count_eq_zero.mpr hx
    · simp [subst, hn, names]
  | agent k ts =>
    rw [subst, names_agent, names_count_sum]
    simp only [List.map_map, Function.comp_def]
    exact sum_zero ts _ (fun t _ => subst_count_self x u t hx)
termination_by t

/-- Every other multiplicity changes by one copy of the replacement per
occurrence of the eliminated name. No linearity assumption is needed. -/
theorem subst_count_ne (x n : Nat) (u t : Term K) (hn : n ≠ x) :
    (subst x u t).names.count n = t.names.count n + t.names.count x * u.names.count n := by
  cases t with
  | name a =>
    by_cases ha : a = x
    · subst a
      simp [subst, names, Ne.symm hn]
    · simp [subst, names, ha, List.count_cons]
  | agent k ts =>
    rw [subst, names_agent, names_agent, names_count_sum, names_count_sum, names_count_sum]
    simp only [List.map_map, Function.comp_def]
    exact sum_affine ts _ _ _ _ (fun t _ => subst_count_ne x n u t hn)
termination_by t

end Term

namespace Equation

/-- Names on either side count as occurrences of the unordered equation. -/
theorem occurs_iff_count_pos (e : Equation K) (n : Nat) :
    e.Occurs n ↔ 0 < e.count n := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change n ∈ p.1.names ∨ n ∈ p.2.names ↔ 0 < p.1.names.count n + p.2.names.count n
    rw [← List.count_pos_iff, ← List.count_pos_iff]
    omega

theorem subst_count_self (x : Nat) (u : Term K) (e : Equation K) (hx : x ∉ u.names) :
    (subst x u e).count x = 0 := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (Term.subst x u p.1).names.count x + (Term.subst x u p.2).names.count x = 0
    rw [Term.subst_count_self x u p.1 hx, Term.subst_count_self x u p.2 hx]

theorem subst_count_ne (x n : Nat) (u : Term K) (e : Equation K) (hn : n ≠ x) :
    (subst x u e).count n = e.count n + e.count x * u.names.count n := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (Term.subst x u p.1).names.count n + (Term.subst x u p.2).names.count n =
      (p.1.names.count n + p.2.names.count n) +
        (p.1.names.count x + p.2.names.count x) * u.names.count n
    rw [Term.subst_count_ne x n u p.1 hn, Term.subst_count_ne x n u p.2 hn, Nat.add_mul]
    omega

end Equation

namespace Configuration

/-- Substitute through the complete configuration, including its interface. -/
def subst (x : Nat) (u : Term S.Kind) (c : Configuration S) : Configuration S :=
  ⟨c.interface.map (Term.subst x u), c.equations.map (Equation.subst x u)⟩

theorem subst_count_self (x : Nat) (u : Term S.Kind) (c : Configuration S)
    (hx : x ∉ u.names) : (c.subst x u).count x = 0 := by
  unfold count subst
  rw [names_count_sum]
  simp only [List.map_map, Function.comp_def]
  rw [sum_zero c.interface _ (fun t _ => Term.subst_count_self x u t hx),
    sum_zero c.equations _ (fun e _ => Equation.subst_count_self x u e hx)]

theorem subst_count_ne (x n : Nat) (u : Term S.Kind) (c : Configuration S) (hn : n ≠ x) :
    (c.subst x u).count n = c.count n + c.count x * u.names.count n := by
  unfold count subst
  rw [names_count_sum, names_count_sum, names_count_sum]
  simp only [List.map_map, Function.comp_def]
  rw [sum_affine c.interface _ _ _ _ (fun t _ => Term.subst_count_ne x n u t hn),
    sum_affine c.equations _ _ _ _ (fun e _ => Equation.subst_count_ne x n u e hn), Nat.add_mul]
  omega

end Configuration

private theorem le_sum_of_mem (ns : List Nat) (n : Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons a ns ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have hh := ih h
      omega

/-- An indirection removes exactly the two occurrences of its bound name;
all other occurrence counts, hence all external labels, are preserved. -/
theorem Indirection.count {c d : Configuration S} (h : Indirection c d) :
    ∃ x, c.count x = 2 ∧ d.count x = 0 ∧ ∀ n, n ≠ x → d.count n = c.count n := by
  obtain ⟨x, u, rest, hxu, hx, hc, _, he, hi, ho⟩ := h
  let a : Configuration S := ⟨c.interface, rest⟩
  have hs : ∀ n, c.count n = a.count n + (Term.name (K := S.Kind) x).names.count n + u.names.count n := by
    intro n
    unfold Configuration.count
    rw [(he.map (Equation.count n)).sum_nat]
    change (c.interface.flatMap Term.names).count n +
      ((Term.name (K := S.Kind) x).names.count n + u.names.count n +
      (rest.map (Equation.count n)).sum) = _
    change _ = (c.interface.flatMap Term.names).count n +
      (rest.map (Equation.count n)).sum + _ + _
    omega
  have hd : d.Equiv (a.subst x u) := ⟨hi, ho⟩
  have hu : u.names.count x = 0 := List.count_eq_zero.mpr hxu
  have hxpos : 0 < a.count x := by
    rcases hx with hx | ⟨e, he, hx⟩
    · have hh := List.count_pos_iff.mpr hx
      change 0 < (c.interface.flatMap Term.names).count x + (rest.map (Equation.count x)).sum
      omega
    · have hh := (Equation.occurs_iff_count_pos e x).mp hx
      have hl := le_sum_of_mem (rest.map (Equation.count x)) (e.count x)
        (List.mem_map.mpr ⟨e, he, rfl⟩)
      change 0 < (c.interface.flatMap Term.names).count x + (rest.map (Equation.count x)).sum
      omega
  have hcx := hs x
  have hnx : (Term.name (K := S.Kind) x).names.count x = 1 := by simp [Term.names]
  have hbound : c.count x ≤ 2 := hc.2.2 x
  have hax : a.count x = 1 := by omega
  refine ⟨x, by omega, ?_, ?_⟩
  · rw [hd.count, Configuration.subst_count_self x u a hxu]
  · intro n hn
    rw [hd.count, Configuration.subst_count_ne x n u a hn, hax, Nat.one_mul, hs n]
    have hz : (Term.name (K := S.Kind) x).names.count n = 0 := by
      simp [Term.names, Ne.symm hn]
    omega

/-- Indirection preserves the free-name interface of a configuration. -/
theorem Indirection.free_iff {c d : Configuration S} (h : Indirection c d) (n : Nat) :
    c.Free n ↔ d.Free n := by
  obtain ⟨x, hc, hd, he⟩ := h.count
  unfold Configuration.Free
  by_cases hn : n = x
  · subst n
    omega
  · rw [he n hn]

/-- Every primitive step preserves each free external label. -/
theorem Step.free_iff {T : List (Rule S)} {c d : Configuration S}
    (h : Step T c d) (n : Nat) : c.Free n ↔ d.Free n := by
  rcases h with h | h
  · exact h.free_iff n
  · exact h.free_iff n

/-- Both primitive reductions are insensitive to equation-list presentation. -/
theorem Step.equiv {T : List (Rule S)} {c c' d d' : Configuration S}
    (h : Step T c d) (hc : c.Equiv c') (hd : d.Equiv d') : Step T c' d' := by
  rcases h with h | h
  · obtain ⟨r, hr, s, hrs, hs, p, rest, hf, hwc, hwd, hi, he, ho⟩ := h
    exact .inl ⟨r, hr, s, hrs, hs, p, rest, hf, hc.wf hwc, hd.wf hwd,
      hc.1.symm.trans (hi.trans hd.1), hc.2.symm.trans he, hd.2.symm.trans ho⟩
  · obtain ⟨x, u, rest, hx, ho, hwc, hwd, he, hi, hdq⟩ := h
    refine .inr ⟨x, u, rest, hx, ?_, hc.wf hwc, hd.wf hwd,
      hc.2.symm.trans he, hd.1.symm.trans (hi.trans ?_), hd.2.symm.trans hdq⟩
    · rw [← hc.1]
      exact ho
    · exact congrArg (List.map (Term.subst x u)) hc.1

/-- Actual reduction can use any alpha-equivalent source representative,
with an alpha-equivalent target; the rule table remains unchanged. -/
theorem Step.alpha_compatible {T : List (Rule S)} {c c' d : Configuration S}
    (h : Step T c d) (hc : c.Alpha c') :
    ∃ d', Step T c' d' ∧ d.Alpha d' := by
  obtain ⟨π, hf, he⟩ := hc
  refine ⟨d.rename π.toFun, (h.rename π).equiv he (.refl _), π, ?_, .refl _⟩
  intro n hn
  exact hf n ((h.free_iff n).mpr hn)

end TreeCalculus.Ix.Rev.Sal
