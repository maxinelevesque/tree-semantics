/-
# Exact component sums for the actual incremental controller

All component counts below come from constructed executions. In particular,
retained lookup, table extension/copying, binary increment, and entry/output
routing are not free. The equality is about the compiled `EvalC` execution,
not a subtraction of upper bounds. Proof grades and physical resources remain
separate from these evaluation-rule counts.

Not proved here: a cold comparison, suspended evaluation, theory migration,
agent equivalence, or allocation/live/peak memory bounds. Remote check pending.
-/
import TreeCalculus.GatSearchPushWorkload

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem gspAppendC {P more : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k w : Nat} (h : Tree.gcRunC P env e r k w) :
    Tree.gcRunC (P ++ more) env e r k w := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    have hi := (List.getElem?_eq_some_iff.mp hf).1
    exact .call ia (by rw [List.getElem?_append_left hi]; exact hf) ib

theorem gspResultCast {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r q : Tree} {k w : Nat} (h : Tree.gcRunC P env e r k w) (he : r=q) :
    Tree.gcRunC P env e q k w := he ▸ h

noncomputable def gspLookupCounts (n : Nat) : Nat × Nat :=
  gspCounts (gspLift (r15SearchLookup_run (r15SearchRows n) n))

theorem gspLookupCounts_run (n : Nat) :
    Tree.gcRunC gspProgram [.fork (Tree.num n) (r15SearchEncode (r15SearchRows n))]
      r15SearchLookupF (Tree.encEnv (gsc14Sized n))
      (gspLookupCounts n).1 (gspLookupCounts n).2 := by
  have h := gspCounts_run (gspLift (r15SearchLookup_run (r15SearchRows n) n))
  exact gspResultCast h (congrArg Tree.encEnv (r15SearchRows_lookup n n (Nat.le_refl _)))

noncomputable def gspStepCounts (n : Nat) : Nat × Nat :=
  gspCounts (gspLift (r15SearchStep_run n (r15SearchRows n)))

theorem gspStepCounts_run (n : Nat) :
    Tree.gcRunC gspProgram [r15SearchStateTree n (r15SearchRows n)] r15SearchStepF
      (r15SearchStateTree (n+1) (r15SearchRows (n+1)))
      (gspStepCounts n).1 (gspStepCounts n).2 := by
  have h := gspCounts_run (gspLift (r15SearchStep_run n (r15SearchRows n)))
  exact gspResultCast h (congrArg (r15SearchStateTree (n+1)) (r15SearchStep_correct n))

noncomputable def gspIncCounts (kN : Tree) : Nat × Nat :=
  gspCounts (gspLift (r15SearchLift (gsuInc_cost kN)))

theorem gspIncCounts_run (kN : Tree) :
    Tree.gcRunC gspProgram [kN] gpwIncF (gpwInc kN)
      (gspIncCounts kN).1 (gspIncCounts kN).2 := gspCounts_run _

noncomputable def gspQueryWeight (Ax kN s : Tree) (n : Nat) : Nat :=
  (gspLookupCounts n).2+gspFirstWeight Ax kN s (gsc14Sized n)+2520

theorem gspQuery_paid (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) : ∃ k,
    Tree.gcRunC gspProgram [gspQueryInput Ax kN s n] gspQueryF
      (gtOpt id (gspWitness Ax s n)) k (gspQueryWeight Ax kN s n) := by
  have il := gspLookupCounts_run n
  obtain ⟨j,ia⟩ := gspFirst_paid Ax kN s (gsc14Sized n)
  simp only [gsc14Acc_eq,hk] at ia
  change Tree.gcRunC _ _ _ (gtOpt id (gspWitness Ax s n)) _ _ at ia
  refine ⟨_,gspWeightCast (by
    unfold gspQueryInput r15SearchStateTree
    repeat gsp_cstep) ?_⟩
  unfold gspQueryWeight
  omega

noncomputable def gspLoopWeight (Ax kN s : Tree) (n : Nat) : Nat → Nat
  | 0 => gspQueryWeight Ax kN s n+2991
  | d+1 => match gspWitness Ax s n with
    | some _ => gspQueryWeight Ax kN s n+3335
    | none => gspQueryWeight Ax kN s n+(gspStepCounts n).2+(gspIncCounts kN).2+
      gspLoopWeight Ax (gpwInc kN) s (n+1) d+4107

theorem gspLoop_paid (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n) : ∃ k,
    Tree.gcRunC gspProgram [gspLoopInput Ax kN s d n] gspLoopF
      (r15SearchControllerOutput (gspSpec Ax s n d)) k (gspLoopWeight Ax kN s n d) := by
  induction d generalizing kN n with
  | zero =>
    obtain ⟨j,iq⟩ := gspQuery_paid Ax kN s n hk
    refine ⟨_,gspWeightCast (by
      simp only [gspLoopInput,r15SearchControllerOutput,gspSpec,r15SearchStateTree,Tree.num]
      repeat gsp_cstep) ?_⟩
    unfold gspLoopWeight
    omega
  | succ d ih =>
    obtain ⟨j,iq⟩ := gspQuery_paid Ax kN s n hk
    have is := gspStepCounts_run n
    have ii := gspIncCounts_run kN
    obtain ⟨z,ir⟩ := ih (gpwInc kN) (n+1) (by rw [gpwInc_val,hk])
    cases hw : gspWitness Ax s n with
    | none =>
      rw [hw] at iq
      simp only [gspSpec,hw]
      refine ⟨_,gspWeightCast (by
        simp only [gspLoopInput,r15SearchControllerOutput,r15SearchStateTree,Tree.num]
        repeat gsp_cstep) ?_⟩
      simp only [gspLoopWeight,hw]
      omega
    | some t =>
      rw [hw] at iq
      simp only [gspSpec,hw]
      refine ⟨_,gspWeightCast (by
        simp only [gspLoopInput,r15SearchControllerOutput,r15SearchStateTree,Tree.num,gtOpt,id]
        repeat gsp_cstep) ?_⟩
      simp only [gspLoopWeight,hw]
      omega

/-- Exact execution of the closed entry, including literal initial preparation.
The sum prices checker calls from the actual reached rows, not all future rows. -/
theorem gspController_paid (Ax s : Tree) (d : Nat) :
    Tree.EvalC gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (gspSpec Ax s 0 d))
      (gspLoopWeight Ax .leaf s 0 d+1309) := by
  obtain ⟨k,il⟩ := gspLoop_paid Ax .leaf s d 0 rfl
  simp only [gspLoopInput,r15SearchStateTree,r15SearchRows,r15SearchEncode,
    Tree.num,Tree.encEnv,List.map_cons,List.map_nil] at il
  have hr : ∃ k, Tree.gcRunC gspProgram [gspInput Ax s d] gspEntryF
      (r15SearchControllerOutput (gspSpec Ax s 0 d)) k (gspLoopWeight Ax .leaf s 0 d+1291) := by
    refine ⟨_,gspWeightCast (by unfold gspInput; repeat gsp_cstep) ?_⟩
    omega
  obtain ⟨j,hr⟩ := hr
  have ht := gcEntry_sim (P := gspProgram) (f := 32) (body := gspEntryF) rfl hr
  exact ht.cast (by omega)

/-- Existing executions have this same component sum by counted determinism. -/
theorem gspController_count_eq {Ax s r : Tree} {d m : Nat}
    (h : Tree.EvalC gspControllerT (gspInput Ax s d) r m) :
    r=r15SearchControllerOutput (gspSpec Ax s 0 d) ∧
      m=gspLoopWeight Ax .leaf s 0 d+1309 :=
  Tree.EvalC.det h (gspController_paid Ax s d)

/-- Internally returned exhaustion includes the last checked row, too. -/
theorem gspReturned_exhausted {Ax s : Tree} {d n : Nat}
    (h : Tree.Eval gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (n,none))) : gspBefore Ax s (n+1) := by
  have he := (gspController_exact Ax s _ d).1 h
  have hp := (r15SearchControllerOutput_injective _ _ he).symm
  have hn := congrArg Prod.fst hp
  have hs := congrArg Prod.snd hp
  have ht := r15SearchController_none_terminal Ax s d 0 hs
  rw [ht] at hn
  have hnot := (r15SearchController_exhaustion Ax s d 0).1 hs
  intro t hsize hc
  apply hnot
  refine ⟨t,t.size,gpwChk_iff.1 hc,?_⟩
  simp only [Nat.zero_add] at hn
  omega

/-- A genuine returned checkpoint can be extended and resumed with a counted
execution; the theorem does not validate arbitrary supplied serialized stores. -/
theorem gspReturned_resume {Ax s : Tree} {d n : Nat}
    (h : Tree.Eval gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (n,none))) (e : Nat) : ∃ a b,
    Tree.EvalC r15SearchIterT
      (.fork (Tree.num 1) (r15SearchStateTree n (r15SearchRows n)))
      (r15SearchStateTree (n+1) (r15SearchRows (n+1))) a ∧
    Tree.EvalC gspResumeT (gspLoopInput Ax (gpwN (n+1)) s e (n+1))
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s (n+1) e)) b := by
  obtain ⟨a,ha,_⟩ := r15SearchIncrement_tree n 1
  obtain ⟨k,hb⟩ := gspLoop_paid Ax (gpwN (n+1)) s e (n+1) (gpwVal_N _)
  have ht := gcEntry_sim (P := gspProgram) (f := 31) (body := gspLoopF) rfl hb
  rw [gspSpec_full Ax s e (n+1) (gspReturned_exhausted h)] at ht
  exact ⟨a,_,ha,ht⟩

end Gat
end TreeCalculus
