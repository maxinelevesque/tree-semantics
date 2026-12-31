/-
Regression for the asymmetric conclusion of QuotientNoClash.
The only change between the instances is the spelling of a bound wire.
-/
import TreeCalculus.IxRevSalNetAncestry

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

def loopPair (x : Nat) : Instance (stemRule 0) := ⟨[.name x, .name x], rfl⟩
def beforeLoop (x : Nat) : Configuration signature := ⟨[], [(loopPair x).equation]⟩
def afterLoop (x : Nat) : Configuration signature := ⟨[], (loopPair x).contribution⟩

private theorem admissible (x : Nat) (hx : x ≠ 0) :
    (loopPair x).WF ∧ (loopPair x).Fresh ∧ (beforeLoop x).WF ∧ (afterLoop x).WF := by
  have wf : (loopPair x).WF := by
    refine ⟨by simp [loopPair, Term.wf_name], ?_⟩
    intro n
    by_cases h : x = n <;> simp [loopPair, Term.names, h]
  refine ⟨wf, ?_, ⟨by simp [beforeLoop], ?_, ?_⟩, ⟨by simp [afterLoop], ?_, ?_⟩⟩
  · simp [Instance.Fresh, loopPair, stemRule, Rule.names, sprout_names, Term.names, Ne.symm hx]
  · intro e he
    have he' : e = (loopPair x).equation := List.mem_singleton.mp he
    subst e
    exact ⟨unary_wf .k rfl _ (Term.wf_name _ _), unary_wf .l rfl _ (Term.wf_name _ _)⟩
  · intro n
    simpa [beforeLoop, Configuration.count, Instance.equation_count] using wf.2 n
  · intro e he
    change e ∈ [Equation.mk (.name x) (sprout (.name 0)), Equation.mk (.name x) (.name 0)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨Term.wf_name _ _, unary_wf .f rfl _ (Term.wf_name _ _)⟩
    · exact ⟨Term.wf_name _ _, Term.wf_name _ _⟩
  · intro n
    change 0 + (((loopPair x).contribution.map (Equation.count n)).sum) ≤ 2
    rw [Instance.contribution_count (stemRule_wf 0).1, Instance.equation_count]
    by_cases h : x = n <;> by_cases hz : 0 = n <;>
      simp [loopPair, stemRule, Rule.names, sprout_names, Term.names, h, hz] <;> omega

private def exchange (n : Nat) := if n = 5 then 6 else if n = 6 then 5 else n

private theorem twice (n : Nat) : exchange (exchange n) = n := by
  by_cases h : n = 5 <;> by_cases k : n = 6 <;> simp [exchange, h, k]

private theorem renameLoop (c d : Configuration signature) (h : c.count 5 = 2) (h0 : c.count 6 = 0)
    (hd : c.rename exchange = d) : c.Alpha d := by
  refine ⟨⟨exchange, exchange, twice, twice⟩, ?_, ?_⟩
  · intro n hn
    unfold Configuration.Free at hn
    by_cases h5 : n = 5
    · subst n
      omega
    by_cases h6 : n = 6
    · subst n
      omega
    simp [exchange, h5, h6]
  · subst d
    exact .refl _

/-- Even the sources agree modulo alpha. They are distinct as literal equations. -/
theorem alpha_control :
    (beforeLoop 5).Alpha (beforeLoop 6) ∧ (afterLoop 5).Alpha (afterLoop 6) ∧
      (loopPair 5).equation ≠ (loopPair 6).equation := by
  have renameAgent (sym : Kind) (n : Nat) :
      Term.rename (K := signature.Kind) exchange (.agent sym [.name n]) =
        .agent sym [.name (exchange n)] := by
    change Term.rename (K := Kind) exchange (.agent sym [.name n]) = .agent sym [.name (exchange n)]
    simp [Term.rename]
  have left : (beforeLoop 5).rename exchange = beforeLoop 6 := by
    let c (x : Nat) : Configuration signature :=
      ⟨[], [Equation.mk (.agent .k [.name x]) (.agent .l [.name x])]⟩
    change (c 5).rename exchange = c 6
    simp only [c, Configuration.rename, List.map_nil, List.map_cons, Equation.rename_mk]
    rw [renameAgent .k 5, renameAgent .l 5]
    rfl
  have right : (afterLoop 5).rename exchange = afterLoop 6 := by
    let c (x : Nat) : Configuration signature :=
      ⟨[], [Equation.mk (.name x) (.agent .f [.name 0]), Equation.mk (.name x) (.name 0)]⟩
    change (c 5).rename exchange = c 6
    simp only [c, Configuration.rename, List.map_nil, List.map_cons, Equation.rename_mk, Term.rename]
    rw [renameAgent .f 0]
    rfl
  have before (n : Nat) : (beforeLoop 5).count n = [5,5].count n := by
    simp [beforeLoop, Configuration.count, Instance.equation_count, loopPair, Term.names]
  have after (n : Nat) : (afterLoop 5).count n = [5,5].count n + [0,0].count n := by
    change 0 + (((loopPair 5).contribution.map (Equation.count n)).sum) = _
    rw [Instance.contribution_count (stemRule_wf 0).1, Instance.equation_count]
    simp [loopPair, stemRule, Rule.names, sprout_names, Term.names]
  refine ⟨renameLoop _ _ (by rw [before]; decide) (by rw [before]; decide) left,
    renameLoop _ _ (by rw [after]; decide) (by rw [after]; decide) right, ?_⟩
  intro he
  have h := congrArg (Equation.count 5) he
  simp [Instance.equation_count, loopPair, Term.names] at h

theorem singleton_literal_failure : ¬ QuotientNoClash [stemRule 0] := by
  intro h
  obtain ⟨hp,fp,sp,rp⟩ := admissible 5 (by decide)
  obtain ⟨hq,fq,sq,rq⟩ := admissible 6 (by decide)
  exact alpha_control.2.2 (h _ List.mem_cons_self _ List.mem_cons_self
    (loopPair 5) (loopPair 6) hp hq fp fq
    ⟨(by intro e; cases e), (by intro e; cases e), [], sp, sq, rp, rq, .alpha alpha_control.2.1⟩)

end TreeCalculus.Ix.Rev.Sal.Net.Overlap
