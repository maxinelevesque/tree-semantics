/-
# Retained failure followed by last-candidate success

The same concrete table produced at bound four is passed to the extension
program. The next table succeeds only at its final candidate. The theorem
charges all four executions (initial construction, failed query, extension,
successful query), rather than treating retained data as free input.

Not proved here: an asymptotic strict comparison against fresh searches or
any improvement to the original bots' funded regions. Uncompiled checkpoint.
-/
import TreeCalculus.GatSearch15Runtime

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def r15SearchKTarget : Tree := gpwImp .leaf (gpwImp .leaf .leaf)

theorem r15SearchK_failure : gpwSearch .leaf 4 r15SearchKTarget = false := by
  rw [←r15Search_answer]
  simp [r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchK_success : gpwSearch .leaf 5 r15SearchKTarget = true :=
  gpwSearch_iff.2 ⟨gpwPK .leaf .leaf,5,GpwChkR.k .leaf .leaf .leaf,by omega⟩

/-- Every candidate preceding the last one fails, even at the larger grade budget. -/
theorem r15SearchK_last :
    (r15SearchCandidates (r15SearchRows 5)).getLast? = some (gpwPK .leaf .leaf) ∧
    r15SearchFirst (gpwAccept .leaf 5 r15SearchKTarget)
      (r15SearchCandidates (r15SearchRows 5)).dropLast = none ∧
    gpwAccept .leaf 5 r15SearchKTarget (gpwPK .leaf .leaf) = true := by
  simp [r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchK_first :
    r15SearchFirst (gpwAccept .leaf 5 r15SearchKTarget)
      (r15SearchCandidates (r15SearchRows 5)) = some (gpwPK .leaf .leaf) := by
  simp [r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchK_compiled_first : ∃ m,
    Tree.EvalC r15SearchFirstQueryT
      (r15SearchQueryInput .leaf (gpwN 5) r15SearchKTarget (r15SearchRows 5))
      (.stem (gpwPK .leaf .leaf)) m ∧
      m ≤ 437*r15SearchQueryCost
        (gsc14AcceptBound Tree.leaf.size (gpwN 5).size 5) (r15SearchRows 5)+18 := by
  simpa only [r15SearchK_first,gtOpt,id] using
    r15SearchFirstQuery_tree .leaf (gpwN 5) r15SearchKTarget 5 (gpwVal_N 5)

/-- The old height order and new size order can choose different witnesses.
This probe tests ordering itself; the actual certificate acceptance predicate
retains the Boolean contract proved below. -/
theorem r15Search_old_order_control :
    r15SearchFirst (fun t => decide (t=Tree.num 3 ∨ t=Tree.fork .leaf .leaf)) (gpwAll 4) =
      some (Tree.num 3) ∧
    r15SearchFirst (fun t => decide (t=Tree.num 3 ∨ t=Tree.fork .leaf .leaf))
      (r15SearchCandidates (r15SearchRows 4)) = some (Tree.fork .leaf .leaf) := by
  simp [r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

theorem r15SearchQuery_tt (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    Tree.Eval r15SearchQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n)) Tree.tt ↔
      gpwPrv Ax n s := by
  obtain ⟨m,hm,_⟩ := r15SearchQuery_tree Ax kN s n hk
  constructor
  · intro h
    have he := Tree.Eval.det h hm.eval
    cases hb : gpwSearch Ax n s with
    | false => rw [hb] at he; cases he
    | true => exact gpwSearch_iff.1 hb
  · intro hp
    have hb := gpwSearch_iff.2 hp
    simpa only [hb,gtBool,Tree.tt,Tree.ff] using hm.eval

theorem r15SearchQuery_ff (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    Tree.Eval r15SearchQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n)) Tree.ff ↔
      ¬gpwPrv Ax n s := by
  obtain ⟨m,hm,_⟩ := r15SearchQuery_tree Ax kN s n hk
  constructor
  · intro h hp
    have he := Tree.Eval.det h ((r15SearchQuery_tt Ax kN s n hk).2 hp)
    cases he
  · intro hp
    have hb : gpwSearch Ax n s=false := by
      cases hb : gpwSearch Ax n s with
      | false => rfl
      | true => exact False.elim (hp (gpwSearch_iff.1 hb))
    simpa only [hb,gtBool,Tree.tt,Tree.ff] using hm.eval

/-- The old API's complete Boolean answer contract, without asserting witness identity. -/
theorem r15Search_old_contract (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    (Tree.Eval r15SearchQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n)) Tree.tt ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.tt) ∧
    (Tree.Eval r15SearchQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n)) Tree.ff ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.ff) := by
  constructor
  · rw [r15SearchQuery_tt Ax kN s n hk,gpwSearchT_tt,hk]
  · rw [r15SearchQuery_ff Ax kN s n hk,gpwSearchT_ff,hk]

def r15SearchExampleCost : Nat :=
  r15SearchIterCost 0 [[]] 4+
  r15SearchQueryCost (gsc14AcceptBound Tree.leaf.size (gpwN 4).size 4) (r15SearchRows 4)+
  r15SearchIterCost 4 (r15SearchRows 4) 1+
  r15SearchQueryCost (gsc14AcceptBound Tree.leaf.size (gpwN 5).size 5) (r15SearchRows 5)

theorem r15Search_failure_then_success : ∃ b q e r,
    Tree.EvalC r15SearchIterT (.fork (Tree.num 4) (r15SearchStateTree 0 [[]]))
      (r15SearchStateTree 4 (r15SearchRows 4)) b ∧
    Tree.EvalC r15SearchQueryT (r15SearchQueryInput .leaf (gpwN 4) r15SearchKTarget (r15SearchRows 4)) Tree.ff q ∧
    Tree.EvalC r15SearchIterT (.fork (Tree.num 1) (r15SearchStateTree 4 (r15SearchRows 4)))
      (r15SearchStateTree 5 (r15SearchRows 5)) e ∧
    Tree.EvalC r15SearchQueryT (r15SearchQueryInput .leaf (gpwN 5) r15SearchKTarget (r15SearchRows 5)) Tree.tt r ∧
    b+q+e+r ≤ 437*r15SearchExampleCost+72 := by
  obtain ⟨b,hb,cb⟩ := r15SearchBuild_tree 4
  obtain ⟨q,hq,cq⟩ := r15SearchQuery_tree .leaf (gpwN 4) r15SearchKTarget 4 (gpwVal_N 4)
  obtain ⟨e,he,ce⟩ := r15SearchIter_tree 1 4 (r15SearchRows 4)
  obtain ⟨r,hr,cr⟩ := r15SearchQuery_tree .leaf (gpwN 5) r15SearchKTarget 5 (gpwVal_N 5)
  simp only [r15SearchK_failure,gtBool] at hq
  simp only [r15SearchK_success,gtBool] at hr
  have he' : Tree.EvalC r15SearchIterT
      (.fork (Tree.num 1) (r15SearchStateTree 4 (r15SearchRows 4)))
      (r15SearchStateTree 5 (r15SearchRows 5)) e := by
    simpa only [r15SearchExtend_correct] using he
  refine ⟨b,q,e,r,hb,hq,he',hr,?_⟩
  simp only [r15SearchExampleCost,Nat.mul_add]
  omega

/-- An actual malformed counter is rejected by the compiled iterator. -/
theorem r15Search_malformed_tree (state a b : Tree) :
    Tree.Eval r15SearchIterT (.fork (.fork a b) state) .leaf := by
  obtain ⟨k,w,hc,_⟩ := (r15SearchIter_malformed state a b).toRunC
  exact (gcEntry_sim (P := r15SearchProgram) (f := 25) (body := r15SearchIterF) rfl hc).eval

/-- Missing retained addresses cannot conjure certificates. -/
theorem r15Search_missing_row : ∃ m,
    Tree.EvalC r15SearchLookupT (.fork (Tree.num 2) (r15SearchEncode [[]])) .leaf m ∧
      m ≤ 437*r15SearchLookupCost 2+18 := r15SearchLookup_tree [[]] 2

end Gat
end TreeCalculus
