/-
# Separate contribution occurrences in the textual calculus

**`separate_contribution_diamond`** formalizes the first interaction-only
case of [Sal18, Proposition 6]: the common reduct contains the two complete
contributions separately. Reinsert both active pairs to get the common
predecessor. The theorem gives all four interaction edges, with multiset
permutations explicit. No no-clash or connectedness hypothesis is needed
for this case, and equal contributions are allowed in separate occurrences.

The well-formedness of the four displayed configurations and freshness of
the two chosen variants are explicit hypotheses. In particular the theorem
does not infer well-formedness of the reconstructed predecessor.

Not proved here. The proper-overlap case of Proposition 6, derivation of
the reconstructed predecessor's well-formedness, the mixed and indirection
cases (Propositions 1–2), Propositions 4–5, and the full reversibility iff
strong upward confluence theorem remain open.
-/
import TreeCalculus.IxRevSalClash

namespace TreeCalculus.Ix.Rev.Sal

/-- Proposition 6's separate-occurrence square, with all endpoint invariants
stated explicitly. This is a commuting diamond, not an obstruction. -/
theorem separate_contribution_diamond {T : List (Rule S)} {r s : Rule S}
    (hr : ∃ r₀ ∈ T, r₀.Renaming r) (hs : ∃ s₀ ∈ T, s₀.Renaming s)
    (hrw : r.WF) (hsw : s.WF) (p : Instance r) (q : Instance s)
    (hpf : p.Fresh) (hqf : q.Fresh)
    (f : List (Term S.Kind)) (rest : List (Equation S.Kind))
    (hb : (Configuration.mk f (p.equation :: q.equation :: rest)).WF)
    (h₁ : (Configuration.mk f (p.equation :: (q.contribution ++ rest))).WF)
    (h₂ : (Configuration.mk f (q.equation :: (p.contribution ++ rest))).WF)
    (hc : (Configuration.mk f (p.contribution ++ (q.contribution ++ rest))).WF) :
    Interaction T ⟨f, p.equation :: q.equation :: rest⟩
      ⟨f, p.equation :: (q.contribution ++ rest)⟩ ∧
    Interaction T ⟨f, p.equation :: q.equation :: rest⟩
      ⟨f, q.equation :: (p.contribution ++ rest)⟩ ∧
    Interaction T ⟨f, p.equation :: (q.contribution ++ rest)⟩
      ⟨f, p.contribution ++ (q.contribution ++ rest)⟩ ∧
    Interaction T ⟨f, q.equation :: (p.contribution ++ rest)⟩
      ⟨f, p.contribution ++ (q.contribution ++ rest)⟩ := by
  obtain ⟨r₀, hr₀, hrr⟩ := hr
  obtain ⟨s₀, hs₀, hss⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨s₀, hs₀, s, hss, hsw, q, p.equation :: rest,
      hqf, hb, h₁, rfl, List.Perm.swap _ _ _, List.perm_middle.symm⟩
  · exact ⟨r₀, hr₀, r, hrr, hrw, p, q.equation :: rest,
      hpf, hb, h₂, rfl, List.Perm.refl _, List.perm_middle.symm⟩
  · exact ⟨r₀, hr₀, r, hrr, hrw, p, q.contribution ++ rest,
      hpf, h₁, hc, rfl, List.Perm.refl _, List.Perm.refl _⟩
  · refine ⟨s₀, hs₀, s, hss, hsw, q, p.contribution ++ rest,
      hqf, h₂, hc, rfl, List.Perm.refl _, ?_⟩
    simpa only [List.append_assoc] using
      (List.Perm.append_right rest
        (List.perm_append_comm (l₁ := p.contribution) (l₂ := q.contribution)))

end TreeCalculus.Ix.Rev.Sal
