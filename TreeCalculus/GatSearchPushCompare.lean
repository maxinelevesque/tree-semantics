/-
# General exact cold comparison on the same reached workload

The specified cold controller reconstructs the table from zero and scans the
whole prefix after every failed round. Both closed entries start at size zero
and stop at the same first success, returning the same serialized state/proof.
`gspComparison_ledger` separates actual repeated checks/collection/rebuilding
from actual retained lookup/extension and routing. Its strict region compares
these component sums, never two upper bounds or assumed total-cost endpoints.

Not proved here: universal strict advantage, an asymptotic separation, physical
sharing/allocation, changing-theory cache reuse, or strategic-agent equivalence.
Remote validation pending.
-/
import TreeCalculus.GatSearchPushCounts

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def gspColdLoopF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 9) (.fork (.var 2) (.call 29 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.case (.call 29 (.fork (.var 8) (.fork (.var 6) (.fork (.var 4) (.var 1))))) (.call 33 (.fork (.var 0) (.fork (.var 8) (.fork (.call 1 (.var 6)) (.fork (.var 4) (.call 25 (.fork (.stem (.var 2)) (.fork .leaf (.fork .leaf .leaf))))))))) (.fork (.var 4) (.stem (.var 0))) .leaf) .leaf))))))

def gspColdEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 33 (.fork (.var 3) (.fork (.var 1) (.fork .leaf
        (.fork (.var 0) (.fork .leaf (.fork .leaf .leaf))))))))

def gspColdProgram : List Tree.FO := gspProgram ++ [gspColdLoopF,gspColdEntryF]

theorem gspColdLiftC {env : List Tree} {e : Tree.FO} {r : Tree} {k w : Nat}
    (h : Tree.gcRunC gspProgram env e r k w) :
    Tree.gcRunC gspColdProgram env e r k w := gspAppendC h

noncomputable def gspCollectCounts (n : Nat) : Nat × Nat :=
  gspCounts (gspLift (r15SearchCollect_run (r15SearchRows n)))

theorem gspCollectCounts_run (n : Nat) :
    Tree.gcRunC gspProgram [r15SearchEncode (r15SearchRows n)] r15SearchCollectF
      (Tree.encEnv (r15SearchCandidates (r15SearchRows n)))
      (gspCollectCounts n).1 (gspCollectCounts n).2 := gspCounts_run _

noncomputable def gspBuildCounts (n : Nat) : Nat × Nat :=
  gspCounts (gspLift (r15SearchIter_run n 0 (r15SearchRows 0)))

theorem gspBuildCounts_run (n : Nat) :
    Tree.gcRunC gspProgram [.fork (Tree.num n) (r15SearchStateTree 0 (r15SearchRows 0))]
      r15SearchIterF (r15SearchStateTree n (r15SearchRows n))
      (gspBuildCounts n).1 (gspBuildCounts n).2 := by
  have h := gspCounts_run (gspLift (r15SearchIter_run n 0 (r15SearchRows 0)))
  apply gspResultCast h
  rw [r15SearchExtend_correct,Nat.zero_add]

noncomputable def gspColdQueryWeight (Ax kN s : Tree) (n : Nat) : Nat :=
  (gspCollectCounts n).2+
    gspFirstWeight Ax kN s (r15SearchCandidates (r15SearchRows n))+1951

theorem gspColdQuery_paid (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) : ∃ k,
    Tree.gcRunC gspProgram [r15SearchQueryInput Ax kN s (r15SearchRows n)] r15SearchFirstQueryF
      (gtOpt id (r15SearchControllerWitness Ax s n)) k (gspColdQueryWeight Ax kN s n) := by
  have ic := gspCollectCounts_run n
  obtain ⟨j,ia⟩ := gspFirst_paid Ax kN s (r15SearchCandidates (r15SearchRows n))
  simp only [gsc14Acc_eq,hk] at ia
  refine ⟨_,gspWeightCast (by
    unfold r15SearchQueryInput r15SearchControllerWitness
    repeat gsp_cstep) ?_⟩
  unfold gspColdQueryWeight
  omega

noncomputable def gspColdLoopWeight (Ax kN s : Tree) (n : Nat) : Nat → Nat
  | 0 => gspColdQueryWeight Ax kN s n+2962
  | d+1 => match gspWitness Ax s n with
    | some _ => gspColdQueryWeight Ax kN s n+3306
    | none => gspColdQueryWeight Ax kN s n+(gspBuildCounts (n+1)).2+(gspIncCounts kN).2+
      gspColdLoopWeight Ax (gpwInc kN) s (n+1) d+4130

theorem gspColdLoop_paid (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n)
    (hp : gspBefore Ax s n) : ∃ k,
    Tree.gcRunC gspColdProgram [gspLoopInput Ax kN s d n] gspColdLoopF
      (r15SearchControllerOutput (gspSpec Ax s n d)) k (gspColdLoopWeight Ax kN s n d) := by
  induction d generalizing kN n with
  | zero =>
    obtain ⟨j,iq⟩ := gspColdQuery_paid Ax kN s n hk
    rw [← gspWitness_full Ax s n hp] at iq
    have iq := gspColdLiftC iq
    refine ⟨_,gspWeightCast (by
      simp only [gspLoopInput,r15SearchControllerOutput,gspSpec,r15SearchStateTree,Tree.num]
      repeat gsp_cstep) ?_⟩
    unfold gspColdLoopWeight
    omega
  | succ d ih =>
    obtain ⟨j,iq⟩ := gspColdQuery_paid Ax kN s n hk
    rw [← gspWitness_full Ax s n hp] at iq
    have iq := gspColdLiftC iq
    have ib := gspColdLiftC (gspBuildCounts_run (n+1))
    have ii := gspColdLiftC (gspIncCounts_run kN)
    cases hw : gspWitness Ax s n with
    | none =>
      obtain ⟨z,ir⟩ := ih (gpwInc kN) (n+1) (by rw [gpwInc_val,hk])
        (gspBefore_step Ax s n hp hw)
      rw [hw] at iq
      simp only [gspSpec,hw]
      refine ⟨_,gspWeightCast (by
        simp only [gspLoopInput,r15SearchControllerOutput,r15SearchStateTree,Tree.num]
        simp only [r15SearchRows,r15SearchStateTree,r15SearchEncode,List.map_cons,List.map_nil,
          Tree.encEnv,Tree.num] at ib
        repeat gsp_cstep) ?_⟩
      simp only [gspColdLoopWeight,hw]
      omega
    | some t =>
      rw [hw] at iq
      simp only [gspSpec,hw]
      refine ⟨_,gspWeightCast (by
        simp only [gspLoopInput,r15SearchControllerOutput,r15SearchStateTree,Tree.num,gtOpt,id]
        repeat gsp_cstep) ?_⟩
      simp only [gspColdLoopWeight,hw]
      omega

def gspColdControllerT : Tree := Tree.fxEntry gspColdProgram 34

theorem gspColdController_paid (Ax s : Tree) (d : Nat) :
    Tree.EvalC gspColdControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (gspSpec Ax s 0 d))
      (gspColdLoopWeight Ax .leaf s 0 d+1311) := by
  obtain ⟨k,il⟩ := gspColdLoop_paid Ax .leaf s d 0 rfl (gspBefore_zero Ax s)
  simp only [gspLoopInput,r15SearchStateTree,r15SearchRows,r15SearchEncode,
    Tree.num,Tree.encEnv,List.map_cons,List.map_nil] at il
  have hr : ∃ k, Tree.gcRunC gspColdProgram [gspInput Ax s d] gspColdEntryF
      (r15SearchControllerOutput (gspSpec Ax s 0 d)) k (gspColdLoopWeight Ax .leaf s 0 d+1293) := by
    refine ⟨_,gspWeightCast (by unfold gspInput; repeat gsp_cstep) ?_⟩
    omega
  obtain ⟨j,hr⟩ := hr
  have ht := gcEntry_sim (P := gspColdProgram) (f := 34) (body := gspColdEntryF) rfl hr
  exact ht.cast (by omega)

def gspOld : Nat → List Tree
  | 0 => []
  | n+1 => r15SearchCandidates (r15SearchRows n)

theorem gspOld_row (n : Nat) :
    gspOld n ++ gsc14Sized n = r15SearchCandidates (r15SearchRows n) := by
  cases n with
  | zero => simp [gspOld,r15SearchCandidates,r15SearchRows,gsc14Sized]
  | succ n => exact (r15SearchCandidates_rows_succ n).symm

theorem gspOld_failed (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n)
    (hp : gspBefore Ax s n) : ∀ t ∈ gspOld n, gpwAccB Ax kN t s=false := by
  intro t ht
  rw [gsc14Acc_eq,hk]
  apply gspBefore_reject Ax s n n hp t
  cases n with
  | zero => cases ht
  | succ n => have hs := (r15SearchCandidates_mem n t).1 ht; omega

noncomputable def gspRejectedWeight (Ax kN s : Tree) (ts : List Tree) : Nat :=
  ts.foldr (fun t w => (gspAcceptCounts Ax kN t s).2+2831+w) 0

theorem gspFirstWeight_append (Ax kN s : Tree) (xs ys : List Tree)
    (hf : ∀ t ∈ xs, gpwAccB Ax kN t s=false) :
    gspFirstWeight Ax kN s (xs++ys) =
      gspRejectedWeight Ax kN s xs+gspFirstWeight Ax kN s ys := by
  revert hf
  induction xs with
  | nil => intro _; simp only [List.nil_append,gspRejectedWeight,List.foldr_nil,Nat.zero_add]
  | cons t ts ih =>
    intro hf
    have ht := hf t (by simp)
    have hr := ih (by intro u hu; exact hf u (by simp [hu]))
    simp only [List.cons_append,gspFirstWeight,ht,Bool.false_eq_true,↓reduceIte,
      gspRejectedWeight,List.foldr_cons] at *
    omega

noncomputable def gspRepeatedWeight (Ax kN s : Tree) (n : Nat) : Nat :=
  gspRejectedWeight Ax kN s (gspOld n)

theorem gspQuery_ledger (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n)
    (hp : gspBefore Ax s n) :
    gspColdQueryWeight Ax kN s n+(gspLookupCounts n).2+569 =
      gspQueryWeight Ax kN s n+gspRepeatedWeight Ax kN s n+(gspCollectCounts n).2 := by
  have he := gspFirstWeight_append Ax kN s (gspOld n) (gsc14Sized n)
    (gspOld_failed Ax kN s n hk hp)
  rw [gspOld_row] at he
  unfold gspColdQueryWeight gspQueryWeight gspRepeatedWeight
  omega

/-- Actual cold components avoided, including repeated checks at their actual
current grade encoding. Fresh generation and collection are separately charged. -/
noncomputable def gspSavedWork (Ax kN s : Tree) (n : Nat) : Nat → Nat
  | 0 => gspRepeatedWeight Ax kN s n+(gspCollectCounts n).2
  | d+1 => match gspWitness Ax s n with
    | some _ => gspRepeatedWeight Ax kN s n+(gspCollectCounts n).2
    | none => gspRepeatedWeight Ax kN s n+(gspCollectCounts n).2+
      (gspBuildCounts (n+1)).2+gspSavedWork Ax (gpwInc kN) s (n+1) d+23

/-- Actual retained lookup/extension and the extra row-query routing cost. -/
noncomputable def gspRetentionWork (Ax kN s : Tree) (n : Nat) : Nat → Nat
  | 0 => (gspLookupCounts n).2+598
  | d+1 => match gspWitness Ax s n with
    | some _ => (gspLookupCounts n).2+598
    | none => (gspLookupCounts n).2+569+(gspStepCounts n).2+
      gspRetentionWork Ax (gpwInc kN) s (n+1) d

theorem gspLoop_ledger (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n)
    (hp : gspBefore Ax s n) :
    gspColdLoopWeight Ax kN s n d+gspRetentionWork Ax kN s n d =
      gspLoopWeight Ax kN s n d+gspSavedWork Ax kN s n d := by
  induction d generalizing kN n with
  | zero =>
    have hq := gspQuery_ledger Ax kN s n hk hp
    simp only [gspColdLoopWeight,gspRetentionWork,gspLoopWeight,gspSavedWork]
    omega
  | succ d ih =>
    have hq := gspQuery_ledger Ax kN s n hk hp
    cases hw : gspWitness Ax s n with
    | some t =>
      simp only [gspColdLoopWeight,gspRetentionWork,gspLoopWeight,gspSavedWork,hw]
      omega
    | none =>
      have hr := ih (gpwInc kN) (n+1) (by rw [gpwInc_val,hk])
        (gspBefore_step Ax s n hp hw)
      simp only [gspColdLoopWeight,gspRetentionWork,gspLoopWeight,gspSavedWork,hw]
      omega

/-- General same-output, same-stopping counted comparison, including early exit.
Neither total execution count is a hypothesis of the savings condition. -/
theorem gspComparison_ledger {Ax s r q : Tree} {d a b : Nat}
    (ha : Tree.EvalC gspControllerT (gspInput Ax s d) r a)
    (hb : Tree.EvalC gspColdControllerT (gspInput Ax s d) q b) :
    r=q ∧ b+gspRetentionWork Ax .leaf s 0 d = a+gspSavedWork Ax .leaf s 0 d+2 := by
  obtain ⟨hr,he⟩ := gspController_count_eq ha
  obtain ⟨hq,hc⟩ := Tree.EvalC.det hb (gspColdController_paid Ax s d)
  have hl := gspLoop_ledger Ax .leaf s d 0 rfl (gspBefore_zero Ax s)
  exact ⟨hr.trans hq.symm,by omega⟩

theorem gspComparison_strict {Ax s r q : Tree} {d a b : Nat}
    (ha : Tree.EvalC gspControllerT (gspInput Ax s d) r a)
    (hb : Tree.EvalC gspColdControllerT (gspInput Ax s d) q b)
    (hs : gspRetentionWork Ax .leaf s 0 d < gspSavedWork Ax .leaf s 0 d+2) :
    r=q ∧ a<b := by
  obtain ⟨hr,hl⟩ := gspComparison_ledger ha hb
  exact ⟨hr,by omega⟩

/-- Every parameter in the component-defined region has actual paid runs. -/
theorem gspComparison_region (Ax s : Tree) (d : Nat)
    (hs : gspRetentionWork Ax .leaf s 0 d < gspSavedWork Ax .leaf s 0 d+2) :
    ∃ r a b, Tree.EvalC gspControllerT (gspInput Ax s d) r a ∧
      Tree.EvalC gspColdControllerT (gspInput Ax s d) r b ∧ a<b := by
  have ha := gspController_paid Ax s d
  have hb := gspColdController_paid Ax s d
  exact ⟨_,_,_,ha,hb,(gspComparison_strict ha hb hs).2⟩

end Gat
end TreeCalculus
