/-
Concrete executed-receiver controls, each an exact EvalC run of the compiled
receiver tree `r15APRReceiver` (weight + 18):
* union with an identical duplicate kept once (status 1, new full state);
* conflicting record at an equal key: whole update refused (status 3, old state);
* misaddressed message: ENTIRE old state (status 0);
* unsorted payload and non-numeral key: rejected by the executed validator
  (status 2, old state).
A path graph shows that one executed round actually transfers a record that
the receiver did not hold initially, and that every executed one-round
schedule is forced to that configuration.
-/
import TreeCalculus.GatAffinePushRecordGossip

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

def r15APRr0 : r15APRRec := ⟨0, 0, 1, true⟩
/-- Same key as `r15APRr0`, different content. -/
def r15APRr0' : r15APRRec := ⟨0, 0, 1, false⟩
def r15APRr1 : r15APRRec := ⟨1, 1, 2, false⟩
def r15APRr2 : r15APRRec := ⟨2, 2, 0, true⟩

/-- Union; the identical record at key 0 is kept once. -/
theorem r15APRExample_merge :
    ∃ N, Tree.EvalC r15APRReceiver
      (.fork (r15APRState 1 [r15APRr0, r15APRr2]) (r15APRMsg 2 1 [r15APRr0, r15APRr1]))
      (.fork (Tree.num 1) (r15APRState 1 [r15APRr0, r15APRr1, r15APRr2])) (N + 18) ∧
      N ≤ 3000 * (1 + 1) + 17000 * Tree.size (r15APRList [r15APRr0, r15APRr1]) +
        10000 * Tree.size (r15APRList [r15APRr0, r15APRr2]) + 5000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecv_accepted r15APRQ r15APRQ_hyp' 1 [r15APRr0, r15APRr2]
    (Tree.num 2) [r15APRr0, r15APRr1] (by decide)
  have e : r15APRMerge [r15APRr0, r15APRr2] [r15APRr0, r15APRr1] =
      some [r15APRr0, r15APRr1, r15APRr2] := by decide
  rw [e] at h
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recv h, hN⟩

/-- A conflicting record at an equal key refuses the whole update. -/
theorem r15APRExample_conflict :
    ∃ N, Tree.EvalC r15APRReceiver
      (.fork (r15APRState 1 [r15APRr0']) (r15APRMsg 0 1 [r15APRr0, r15APRr1]))
      (.fork (Tree.num 3) (r15APRState 1 [r15APRr0'])) (N + 18) ∧
      N ≤ 3000 * (1 + 1) + 17000 * Tree.size (r15APRList [r15APRr0, r15APRr1]) +
        10000 * Tree.size (r15APRList [r15APRr0']) + 5000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecv_accepted r15APRQ r15APRQ_hyp' 1 [r15APRr0']
    (Tree.num 0) [r15APRr0, r15APRr1] (by decide)
  have e : r15APRMerge [r15APRr0'] [r15APRr0, r15APRr1] = none := by decide
  rw [e] at h
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recv h, hN⟩

/-- A message addressed to peer 2 leaves peer 1's entire state unchanged. -/
theorem r15APRExample_misaddressed :
    ∃ N, Tree.EvalC r15APRReceiver
      (.fork (r15APRState 1 [r15APRr2]) (r15APRMsg 0 2 [r15APRr0]))
      (.fork .leaf (r15APRState 1 [r15APRr2])) (N + 18) ∧ N ≤ 3000 * (1 + 1) + 5000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecv_unaddressed r15APRQ 1 [r15APRr2]
    (r15APRMsg 0 2 [r15APRr0]) (by
      intro uT Ru h
      cases h)
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recv h, hN⟩

/-- An unsorted payload is rejected by the executed validator. -/
theorem r15APRExample_unsorted :
    ∃ N, Tree.EvalC r15APRReceiver
      (.fork (r15APRState 1 []) (r15APRMsg 0 1 [r15APRr1, r15APRr0]))
      (.fork (Tree.num 2) (r15APRState 1 [])) (N + 18) ∧
      N ≤ 3000 * (1 + 1) + 7000 * Tree.size (r15APRList [r15APRr1, r15APRr0]) + 5000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecv_rejected r15APRQ r15APRQ_hyp' 1 []
    (Tree.num 0) (r15APRList [r15APRr1, r15APRr0]) (by decide)
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recv h, hN⟩

/-- A payload whose key is not a unary numeral. -/
def r15APRBadPayload : Tree :=
  .fork (.fork (.fork .leaf .leaf) (r15APRContent r15APRr0)) .leaf

theorem r15APRExample_nonnumeral :
    ∃ N, Tree.EvalC r15APRReceiver
      (.fork (r15APRState 1 []) (.fork (.fork (Tree.num 0) (Tree.num 1)) r15APRBadPayload))
      (.fork (Tree.num 2) (r15APRState 1 [])) (N + 18) ∧
      N ≤ 3000 * (1 + 1) + 7000 * Tree.size r15APRBadPayload + 5000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRRecv_rejected r15APRQ r15APRQ_hyp' 1 []
    (Tree.num 0) r15APRBadPayload (by decide)
  exact ⟨N, gcEntry_sim r15APRQ_hyp'.recv h, hN⟩

/-! ## A path graph: one executed round transfers a record -/

/-- Edges `0 → 1` and `1 → 2`. -/
def r15APRPath : r15AffineGraph 3 2 :=
  ⟨fun e => if e.val = 0 then 0 else 1, fun e => if e.val = 0 then 1 else 2⟩

def r15APRPathB : r15AffineOffset 2 := fun e => decide (e.val = 0)

/-- Initially peer 0 does not hold edge 1's record (it is not incident). -/
theorem r15APRPath_initial :
    ¬ ∃ r ∈ r15APRKnowList r15APRPath r15APRPathB 0 0, r.key = (1 : Fin 2).val := by
  rw [r15APRKnowList_holds]
  decide

/-- After one round peer 0 holds it (received from peer 1). -/
theorem r15APRPath_round1 :
    ∃ r ∈ r15APRKnowList r15APRPath r15APRPathB 1 0, r.key = (1 : Fin 2).val := by
  rw [r15APRKnowList_holds, r15APKnow_iff]
  unfold r15APReach
  refine ⟨1, Or.inl rfl, .forward 0 (.nil 1), ?_⟩
  simp [r15AffineWalkLength]

/-- Every executed one-round schedule of the actual trees yields that state. -/
theorem r15APRPath_exec (S : Fin 3 → Tree) (h : r15APRExec r15APRPath r15APRPathB 1 S) :
    S 0 = r15APRConfig r15APRPath r15APRPathB 1 0 :=
  congrFun (r15APRExec_eq r15APRPath r15APRPathB h) 0

end Gat
end TreeCalculus
