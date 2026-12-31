/-
# Exact occurrence counts for interaction contributions

**`Instance.contribution_count`** says that a contribution contains the
active pair's name occurrences plus the scheme's internal occurrences.
**`Interaction.count`** lifts this to a whole step, and
**`Interaction.free_iff`** proves preservation of free external labels.
These are the counting invariants implicit in [Sal18, Propositions 4–6].
**`separate_predecessor_wf`** reconstructs well-formedness of Proposition 6's
separate-occurrence predecessor from the given sources and common reduct.

Not proved here. Indirection's name-count invariant, the proper-overlap
case of Proposition 6, and Propositions 1–2 and 4–5 are not proved here.
-/
import TreeCalculus.IxRevSalAlpha
import TreeCalculus.IxRevSalOccurrences

namespace TreeCalculus.Ix.Rev.Sal

private theorem flatMap_count (ts : List (Term K)) (n : Nat) :
    (ts.flatMap Term.names).count n = (ts.map (fun t => t.names.count n)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.count_append, List.map_cons,
      List.sum_cons, ih]

private theorem zip_count (as bs : List (Term K)) (h : as.length = bs.length) (n : Nat) :
    ((List.zipWith Equation.mk as bs).map (Equation.count n)).sum =
      (as.flatMap Term.names).count n + (bs.flatMap Term.names).count n := by
  induction as generalizing bs with
  | nil =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero h.symm
    subst bs
    rfl
  | cons a as ih =>
    cases bs with
    | nil => simp only [List.length_cons, List.length_nil] at h; omega
    | cons b bs =>
      have hl : as.length = bs.length := by
        simp only [List.length_cons] at h
        omega
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.count_append]
      change (a.names.count n + b.names.count n) + _ = _
      rw [ih bs hl]
      omega

namespace Instance

/-- The active equation retains precisely the names in its auxiliaries. -/
theorem equation_count {r : Rule S} (p : Instance r) (n : Nat) :
    p.equation.count n = (p.args.flatMap Term.names).count n := by
  change (Term.agent r.left (p.args.take (S.arity r.left))).names.count n +
    (Term.agent r.right (p.args.drop (S.arity r.left))).names.count n = _
  rw [Term.names_agent, Term.names_agent]
  have he := congrArg (fun ts : List (Term S.Kind) => (ts.flatMap Term.names).count n)
    (List.take_append_drop (S.arity r.left) p.args)
  simpa only [List.flatMap_append, List.count_append] using he

/-- Exact multiplicity before any indirection [Sal18, section 2 notation]. -/
theorem contribution_count {r : Rule S} (hr : r.patterns.length = r.arity)
    (p : Instance r) (n : Nat) :
    (p.contribution.map (Equation.count n)).sum = p.equation.count n + r.names.count n := by
  rw [equation_count]
  exact zip_count p.args r.patterns (p.length_eq.trans hr.symm) n

end Instance

/-- Name multiplicities change only by adding the chosen variant's internal
names. The well-formed target prevents accidental capture by those names. -/
theorem Interaction.count {T : List (Rule S)} {c d : Configuration S}
    (h : Interaction T c d) :
    ∃ s : Rule S, s.WF ∧ ∀ n, d.count n = c.count n + s.names.count n := by
  obtain ⟨r, _, s, _, hsw, p, rest, _, _, _, hi, he, ho⟩ := h
  refine ⟨s, hsw, ?_⟩
  intro n
  unfold Configuration.count
  rw [hi, (he.map (Equation.count n)).sum_nat, (ho.map (Equation.count n)).sum_nat]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  rw [p.contribution_count hsw.1]
  omega

/-- Interaction preserves free labels, even though it introduces bound names. -/
theorem Interaction.free_iff {T : List (Rule S)} {c d : Configuration S}
    (h : Interaction T c d) (n : Nat) : c.Free n ↔ d.Free n := by
  obtain ⟨s, hs, he⟩ := h.count
  have hc : d.count n ≤ 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := h
    exact hd.2.2 n
  have hn := he n
  rcases hs.2.2 n with hz | ht
  · unfold Configuration.Free
    omega
  · unfold Configuration.Free
    omega

/-- Proposition 6's separate-occurrence predecessor inherits its term
arities from the two sources and its linearity from the common reduct. -/
theorem separate_predecessor_wf {r s : Rule S}
    (hr : r.WF) (hs : s.WF) (p : Instance r) (q : Instance s)
    (f : List (Term S.Kind)) (rest : List (Equation S.Kind))
    (h₁ : (Configuration.mk f (p.equation :: (q.contribution ++ rest))).WF)
    (h₂ : (Configuration.mk f (q.equation :: (p.contribution ++ rest))).WF)
    (hc : (Configuration.mk f (p.contribution ++ (q.contribution ++ rest))).WF) :
    (Configuration.mk f (p.equation :: q.equation :: rest)).WF := by
  refine ⟨h₁.1, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact h₁.2.1 _ (List.mem_cons_self)
    · exact h₂.2.1 _ (List.mem_cons_self)
    · exact h₁.2.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ he))
  · intro n
    have hn := hc.2.2 n
    simp only [List.map_append, List.sum_append] at hn
    change (f.flatMap Term.names).count n +
      ((p.equation :: q.equation :: rest).map (Equation.count n)).sum ≤ 2
    simp only [List.map_cons, List.sum_cons]
    rw [p.contribution_count hr.1, q.contribution_count hs.1] at hn
    omega

/-- Proposition 6's separate-occurrence case, with predecessor
well-formedness derived rather than supplied as a premise. -/
theorem separate_contribution_diamond_wf {T : List (Rule S)} {r s : Rule S}
    (hr : ∃ r₀ ∈ T, r₀.Renaming r) (hs : ∃ s₀ ∈ T, s₀.Renaming s)
    (hrw : r.WF) (hsw : s.WF) (p : Instance r) (q : Instance s)
    (hpf : p.Fresh) (hqf : q.Fresh)
    (f : List (Term S.Kind)) (rest : List (Equation S.Kind))
    (h₁ : (Configuration.mk f (p.equation :: (q.contribution ++ rest))).WF)
    (h₂ : (Configuration.mk f (q.equation :: (p.contribution ++ rest))).WF)
    (hc : (Configuration.mk f (p.contribution ++ (q.contribution ++ rest))).WF) :
    ∃ b : Configuration S, b.WF ∧
      Interaction T b ⟨f, p.equation :: (q.contribution ++ rest)⟩ ∧
      Interaction T b ⟨f, q.equation :: (p.contribution ++ rest)⟩ := by
  have hb := separate_predecessor_wf hrw hsw p q f rest h₁ h₂ hc
  have hd := separate_contribution_diamond hr hs hrw hsw p q hpf hqf f rest hb h₁ h₂ hc
  exact ⟨⟨f, p.equation :: q.equation :: rest⟩, hb, hd.1, hd.2.1⟩

end TreeCalculus.Ix.Rev.Sal
