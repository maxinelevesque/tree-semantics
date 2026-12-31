import TreeCalculus.IxRevSalNetUniform
import TreeCalculus.IxRevSalNetObstruction

namespace TreeCalculus.Ix.Rev.Sal.Net

/-- Compare both ends modulo the same equivalence. This inverse property
is restricted to isolated nonempty interactions at a fixed interface. -/
def IsolatedInverse (T : List (Rule S)) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, ∀ p : Instance r, ∀ q : Instance s,
    p.WF → q.WF → p.Fresh → q.Fresh → p.contribution ≠ [] → q.contribution ≠ [] →
    ∀ I : List (Term S.Kind),
      (Configuration.mk (S := S) I [p.equation]).WF →
      (Configuration.mk (S := S) I [q.equation]).WF →
      (Configuration.mk (S := S) I p.contribution).WF →
      (Configuration.mk (S := S) I q.contribution).WF →
      Equivalent (S := S) ⟨I,p.contribution⟩ ⟨I,q.contribution⟩ →
      Equivalent (S := S) ⟨I,[p.equation]⟩ ⟨I,[q.equation]⟩

theorem isolated_of_uniform {T : List (Rule S)} (h : QuotientNoClash T) :
    IsolatedInverse T := by
  intro r hr s hs p q hp hq fp fq np nq I a b c d e
  rw [h r hr s hs p q hp hq fp fq ⟨np,nq,I,a,b,c,d,e⟩]
  exact .refl _

/-- Permit an arbitrary equivalence chain before, between or after interactions. -/
def HistoryStep (T : List (Rule S)) (a b : Configuration S) :=
  Equivalent a b ∨ Interaction T a b

theorem history_origin {T : List (Rule S)} {a b : Configuration S} {k : Nat}
    (p : Ars.Run (HistoryStep T) a k b) (hb : b.WF)
    (h : ∀ N, ¬ Step T N (of b hb)) : Equivalent a b := by
  induction p with
  | refl => exact .refl _
  | step f _ ih =>
    have e := ih hb h
    rcases f with f | f
    · exact .trans f e
    · have fi := f
      obtain ⟨_,_,_,_,_,_,_,_,ha,hm,_⟩ := f
      exact (h _ ((of_eq_iff hm hb).mpr e ▸ step_of_interaction ha hm fi)).elim

namespace Overlap

theorem no_common_history :
    ¬ ∃ a k l, Ars.Run (HistoryStep table) a k sourceR ∧
      Ars.Run (HistoryStep table) a l sourceS := by
  rintro ⟨a,k,l,p,q⟩
  exact sources_not_equivalent (.trans (.symm (history_origin p sourceR_wf no_incoming.1))
    (history_origin q sourceS_wf no_incoming.2))

theorem no_common_ancestor :
    ¬ ∃ N k l, Ars.Run (Step table) N k netR ∧ Ars.Run (Step table) N l netS := by
  have origin {N M : Object signature} {n : Nat} (p : Ars.Run (Step table) N n M)
      (h : ∀ Z, ¬ Step table Z M) : N = M := by
    induction p with
    | refl => rfl
    | step hs _ ih => exact (h _ (ih h ▸ hs)).elim
  rintro ⟨N,k,l,p,q⟩
  exact net_peak.1 ((origin p no_incoming.1).symm.trans (origin q no_incoming.2))

theorem isolated_failure : ¬ IsolatedInverse table := by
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
  exact sources_not_equivalent (h _ (by simp [table]) _ (by simp [table]) pairR pairS
    hr hs fresh.1 fresh.2 contribution_comparison.2.1 contribution_comparison.2.2.1
    [.name 10] sourceR_wf sourceS_wf resultR_wf resultS_wf (.symm (.indirection indirections.1)))

end Overlap
end TreeCalculus.Ix.Rev.Sal.Net
