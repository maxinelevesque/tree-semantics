/-
# All-raw counted execution of the unchanged 29-function recursive checker

Unlike accepted-case r15RefRecursiveCost, the recurrence here
has proved helper bounds on every decoded branch. Both children are paid
because the actual first-order call arguments evaluate both recursively.

Not proved here: polynomial work for arbitrary old payloads, original-S1
refusal, proof search, physical allocation, evaluator fuel or paid production.
-/
import TreeCalculus.GatRefusalPushHelpers

namespace TreeCalculus
namespace Gat

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 500000

/-- All storage/result-dependent work is explicit, including rejection. -/
def grpRecursiveCost (Ax : Tree) : Tree → Nat
  | .fork a b => gsuChkCost Ax .leaf (.fork a b)+10000
  | .stem (.fork (.stem (.leaf)) (.fork p q)) =>
      grpRecursiveCost Ax p+grpRecursiveCost Ax q+
        grpMPWork (r15RefRecursive Ax p) (r15RefRecursive Ax q)+1000
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.fork kN p)) =>
      grpRecursiveCost Ax p+r15RefNecWork kN p+1000
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.fork p q))) =>
      grpRecursiveCost Ax p+grpRecursiveCost Ax q+
        grpReuseWork kN p (r15RefRecursive Ax p) (r15RefRecursive Ax q)+1000
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.fork kN q)) =>
      grpRecursiveCost Ax q+grpSealWork kN q (r15RefRecursive Ax q)+1000
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.fork p q))) =>
      grpRecursiveCost Ax p+grpRecursiveCost Ax q+
        grpTailWork kN p q (r15RefRecursive Ax p) (r15RefRecursive Ax q)+1000
  | _ => 1000

/-- No acceptedness or shape premise: every raw certificate executes. -/
theorem grpRecursive_cost (Ax : Tree) : ∀ t,
    Tree.gcRunLe r15RefRecursiveProgram [.fork Ax t] r15RefRecursiveF
      (r15RefRecursive Ax t) (grpRecursiveCost Ax t)
  | .fork a b => by
      have io := r15RefRecursiveOld_cost (gsuChk_cost Ax .leaf (.fork a b))
      have iu := grpUnwrap_cost (gpwChkT Ax .leaf (.fork a b))
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.leaf)) (.fork p q)) => by
      have ip := grpRecursive_cost Ax p
      have iq := grpRecursive_cost Ax q
      have ih := grpMP_cost (r15RefRecursive Ax p) (r15RefRecursive Ax q)
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.fork kN p)) => by
      have ip := grpRecursive_cost Ax p
      have ih := grpNec_cost kN p (r15RefRecursive Ax p)
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.fork p q))) => by
      have ip := grpRecursive_cost Ax p
      have iq := grpRecursive_cost Ax q
      have ih := grpReuse_cost kN p (r15RefRecursive Ax p) (r15RefRecursive Ax q)
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.fork kN q)) => by
      have iq := grpRecursive_cost Ax q
      have ih := grpSeal_cost kN q (r15RefRecursive Ax q)
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.fork p q))) => by
      have ip := grpRecursive_cost Ax p
      have iq := grpRecursive_cost Ax q
      have ih := grpTail_cost kN p q (r15RefRecursive Ax p) (r15RefRecursive Ax q)
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .leaf => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem .leaf => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.stem a) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork .leaf a) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.fork a b) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.fork a b)) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.fork a b))) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.fork a b)))) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.fork a b))))) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.fork a b)))))) c) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.stem (a))))))) b) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.leaf)) (.leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.leaf)) (.stem a)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.leaf))) (.leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.leaf))) (.stem a)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN .leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.stem a))) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.stem a)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.stem a)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.stem a)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN .leaf)) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.stem a))) => by
      simp only [r15RefRecursive, grpRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run

def grpRecursiveRuntime (Ax t : Tree) : Nat := 717*grpRecursiveCost Ax t+18

/-- Total EvalC execution of entry 28 in the EXISTING 29-function program. -/
theorem grpRecursive_eval (Ax t : Tree) : ∃ n,
    Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (r15RefRecursive Ax t) n ∧
      n ≤ grpRecursiveRuntime Ax t := by
  obtain ⟨j, w, hc, hj⟩ := (grpRecursive_cost Ax t).toRunC
  have hw := (Tree.gcRunC_le (P := r15RefRecursiveProgram) (V := 50) (W := 717)
    (by omega) (by omega) (by decide +kernel) r15RefRecursiveProgram_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := r15RefRecursiveProgram) (f := 28)
    (body := r15RefRecursiveF) rfl hc
  refine ⟨_, he, ?_⟩
  have hm := Nat.mul_le_mul_left 717 hj
  unfold grpRecursiveRuntime
  omega

/-- Output AND bound for every actual run, also on malformed inputs. -/
theorem grpRecursive_runtime {Ax t r : Tree} {n : Nat}
    (h : Tree.EvalC r15RefRecursiveChecker (.fork Ax t) r n) :
    r = r15RefRecursive Ax t ∧ n ≤ grpRecursiveRuntime Ax t := by
  obtain ⟨j, hj, hb⟩ := grpRecursive_eval Ax t
  obtain ⟨he, hn⟩ := Tree.EvalC.det h hj
  exact ⟨he, by omega⟩

theorem grpRecursive_accept_iff (Ax t s : Tree) :
    (∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem s) n) ↔
      grc14DagTreeCheck Ax t = some s := by
  constructor
  · rintro ⟨n, hn⟩
    exact (grpNative_iff Ax t s).1 (grpRecursive_runtime hn).1.symm
  · intro h
    obtain ⟨n, hn, _⟩ := grpRecursive_eval Ax t
    exact ⟨n, by rw [(grpNative_iff Ax t s).2 h] at hn; exact hn⟩

/-- Rejection is total execution to bare leaf, not lack of an accepting run. -/
theorem grpRecursive_reject_iff (Ax t : Tree) :
    (∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax t) .leaf n ∧
      n ≤ grpRecursiveRuntime Ax t) ↔ grc14DagTreeCheck Ax t = none := by
  constructor
  · rintro ⟨n, hn, _⟩
    exact (grpNative_reject_iff Ax t).1 (grpRecursive_runtime hn).1.symm
  · intro h
    obtain ⟨n, hn, hb⟩ := grpRecursive_eval Ax t
    rw [(grpNative_reject_iff Ax t).2 h] at hn
    exact ⟨n, hn, hb⟩

/-- Conditional own-box soundness of any accepting execution. -/
theorem grpRecursive_true {Ax t s : Tree} {n : Nat}
    (hAx : grc14DagAxTrue Ax)
    (h : Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem s) n) :
    grc14DagTrue Ax s :=
  grc14DagTreeCheck_true hAx ((grpRecursive_accept_iff Ax t s).1 ⟨n, h⟩)

/-- Semantic bottom rejection, as distinct from malformed-input rejection. -/
theorem grpBottom_rejected (t : Tree) :
    ¬ ∃ n, Tree.EvalC r15RefRecursiveChecker (.fork gpwAx0 t) (.stem .leaf) n := by
  rintro ⟨n, hn⟩
  exact grpRecursive_true grc14DagAx0_true hn

/-- Literal bad tags, child framing and underfunded nec are executable controls. -/
theorem grpRaw_controls (Ax : Tree) :
    r15RefRecursive Ax .leaf = .leaf ∧
    r15RefRecursive Ax (.stem (.fork (.fork .leaf .leaf) .leaf)) = .leaf ∧
    r15RefRecursive Ax (grc14DagCode (.mp (.old .leaf) (.old .leaf))) = .leaf ∧
    r15RefRecursive Ax
      (grc14DagCode (.nec .leaf (.old (gpwPK .leaf .leaf)))) = .leaf := by
  simp [r15RefRecursive, grc14DagCode, Tree.num, r15RefRecMP, r15RefRecNec,
    gpwChkT, gpwKT, gpwPK, r15RefUnwrap, gpwOptT, gpwLL_eq, gpwSizeB_val,
    gpwVal, Tree.size]

/-- Accepted old leaves and actual failing executions use the same entry. -/
theorem grpRaw_control_runs (Ax : Tree) :
    (∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax .leaf) .leaf n ∧
      n ≤ grpRecursiveRuntime Ax .leaf) ∧
    (∃ n, Tree.EvalC r15RefRecursiveChecker
      (.fork Ax (grc14DagCode (.old (gpwPK .leaf .leaf))))
      (.stem (gpwImp .leaf (gpwImp .leaf .leaf))) n) := by
  constructor
  · simpa only [r15RefRecursive] using grpRecursive_eval Ax .leaf
  · exact (grpRecursive_accept_iff _ _ _).2
      (grc14DagTreeCheck_complete (.old (.k .leaf .leaf .leaf)))

/-- Both children are individually valid; their literal endpoints disagree. -/
theorem grpWrongEndpoint_run (Ax : Tree) :
    let t := grc14DagCode (.mp (.old (gpwPK .leaf .leaf)) (.old (gpwPK .leaf .leaf)))
    ∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax t) .leaf n ∧
      n ≤ grpRecursiveRuntime Ax t := by
  have h : r15RefRecursive Ax
      (grc14DagCode (.mp (.old (gpwPK .leaf .leaf)) (.old (gpwPK .leaf .leaf)))) = .leaf := by
    simp [grc14DagCode, Tree.num, r15RefRecursive, r15RefRecMP, gpwPK, gpwImp,
      gpwChkT, gpwKT, r15RefUnwrap, gpwOptT]
  simpa only [h] using grpRecursive_eval Ax
    (grc14DagCode (.mp (.old (gpwPK .leaf .leaf)) (.old (gpwPK .leaf .leaf))))

/-- An invalid reference is an invalid literal opcode in this fixed grammar;
the recursive checker has no arbitrary external reference table. -/
theorem grpBadReference_run (Ax p q : Tree) :
    let t := .stem (.fork (.fork .leaf .leaf) (.fork p q))
    ∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax t) .leaf n ∧
      n ≤ grpRecursiveRuntime Ax t := by
  simpa only [r15RefRecursive] using
    grpRecursive_eval Ax (.stem (.fork (.fork .leaf .leaf) (.fork p q)))

/-- Raw numeral interpretation is total, including ignored fork payloads.
The actual insufficient-grade branch is executed, not a recurrence default. -/
theorem grpRawNumeral_run (Ax payload : Tree) :
    let t := grc14DagCode (.nec (.fork payload .leaf) (.old (gpwPK .leaf .leaf)))
    ∃ n, Tree.EvalC r15RefRecursiveChecker (.fork Ax t) .leaf n ∧
      n ≤ grpRecursiveRuntime Ax t := by
  have h : r15RefRecursive Ax
      (grc14DagCode (.nec (.fork payload .leaf) (.old (gpwPK .leaf .leaf)))) = .leaf := by
    simp [grc14DagCode, Tree.num, r15RefRecursive, r15RefRecNec, gpwPK,
      gpwChkT, gpwKT, r15RefUnwrap, gpwOptT, gpwLL_eq, gpwSizeB_val,
      gpwVal, Tree.size]
  simpa only [h] using grpRecursive_eval Ax
    (grc14DagCode (.nec (.fork payload .leaf) (.old (gpwPK .leaf .leaf))))

end Gat
end TreeCalculus
