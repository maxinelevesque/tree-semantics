/-
Compare complete contributions at a shared interface with exactly the
equivalence used by Step. This tests one explicit convention. It makes
no identification with a paper definition or a graphical implementation.
-/
import TreeCalculus.IxRevSalNetPeak
import TreeCalculus.IxRevSalNetSyntax

namespace TreeCalculus.Ix.Rev.Sal.Net

def QuotientClash {r s : Rule S} (p : Instance r) (q : Instance s) : Prop :=
  p.contribution ≠ [] ∧ q.contribution ≠ [] ∧
  ∃ I : List (Term S.Kind),
    (Configuration.mk (S := S) I [p.equation]).WF ∧
    (Configuration.mk (S := S) I [q.equation]).WF ∧
    (Configuration.mk (S := S) I p.contribution).WF ∧
    (Configuration.mk (S := S) I q.contribution).WF ∧
    Equivalent (S := S) ⟨I, p.contribution⟩ ⟨I, q.contribution⟩

def QuotientNoClash (T : List (Rule S)) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, ∀ p : Instance r, ∀ q : Instance s,
    p.WF → q.WF → p.Fresh → q.Fresh → QuotientClash p q → p.equation = q.equation

namespace Overlap

theorem contribution_comparison : ¬ Clash pairR pairS ∧ QuotientClash pairR pairS := by
  constructor
  · intro h
    have bad : 1 = 2 := h.1.length_eq
    contradiction
  · exact ⟨(by intro h; cases h), (by intro h; cases h), [.name 10],
      sourceR_wf, sourceS_wf, resultR_wf, resultS_wf, .symm (.indirection indirections.1)⟩

theorem uniform_exclusion : NoClash table ∧ ¬ QuotientNoClash table := by
  refine ⟨reversible.1, ?_⟩
  intro h
  have hr : pairR.WF := by
    refine ⟨?_, ?_⟩
    · simp [pairR, Term.wf_name]
    · intro n
      by_cases hn : n = 10 <;> simp [pairR, Term.names, hn, eq_comm]
  have hs : pairS.WF := by
    refine ⟨?_, ?_⟩
    · simp [pairS, Term.wf_name, ground_wf]
    · intro n
      by_cases hn : n = 10 <;> simp [pairS, Term.names, ground_names, hn, eq_comm]
  have he := h _ (by simp [table]) _ (by simp [table]) pairR pairS hr hs
    fresh.1 fresh.2 contribution_comparison.2
  unfold Instance.equation at he
  rcases (Equation.mk_eq_iff ..).mp he with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

end Overlap
end TreeCalculus.Ix.Rev.Sal.Net
