/-
# Computed S-shortcut and recursive continuation composition

These lemmas realize constructor inspection after a genuine recursive result.
They operate on the retained root and the current grown heap, preserve the
caller stack and pay every extra read introduced by the recursive wrapper.
The computed K shortcut and the full right-branch continuation are separate
actual machine paths, rather than assumed callbacks or semantic expansion.

Not proved here: generic successful-fuel evaluator simulation, a recursive
polynomial, source conversion, paid graph I/O or fixed-program separation.
-/
import TreeCalculus.ReflHeapPushRecursive

namespace TreeCalculus
namespace Tree

def rhpSInspectBudget (H : r15HeapStore) (xz : Nat) : Nat :=
  (r15HeapRead H xz).2 +
    match r15HeapLookup H xz with
    | some (.fork u _) => (r15HeapRead H u).2 + 3
    | _ => 2

def rhpSAfterInspect (D : rhpRuntime) (f : rhpCall) (y xz : Nat)
    (answer : Option Nat) (k : rhpRStack) : rhpRCfg :=
  match answer with
  | some w => ⟨D, .record f (rhpUnaryOf w), k⟩
  | none => rhpSRight D f (rhpUnaryOf y) (rhpUnaryOf xz) k

/-- Works for every raw successful inspection, with the computed result held
in a real S frame and arbitrary outer callers. No canonicality or desired
evaluation endpoint is assumed to replace a machine operation. -/
theorem rhpRSInspect_runs (S : r15HeapMachine) (f : rhpCall) (y xz : Nat)
    (answer : Option Nat) (hK : r15HeapKRoot S.store xz = some answer) (k : rhpRStack) :
    rhpRRuns ⟨rhpRuntimeOf S, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf y) :: k⟩
      (rhpSAfterInspect (rhpRuntimeOf S) f y xz answer k) (rhpSInspectBudget S.store xz) := by
  let D := rhpRuntimeOf S
  let resume := rhpRResume.sInspect f (rhpUnaryOf y) (rhpUnaryOf xz)
  have h0 : (rhpRControl
      ⟨D, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf y) :: k⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf xz) []) resume, k⟩) := rfl
  cases ha : r15HeapLookup S.store xz with
  | none => simp [r15HeapKRoot, ha] at hK
  | some cell =>
    have hread : (r15HeapRead S.store xz).1 = some cell := ha
    have hA := rhpRRuns_primitive
      (by simpa only [hread, Option.map_some] using rhpRead_runs S.store xz []) D resume k
    have hp := rhpRRuns_trans (rhpRRuns_control h0) hA
    cases cell with
    | leaf =>
      have hq : answer = none := by simpa [r15HeapKRoot, ha] using hK.symm
      subst answer
      have hc : (rhpRControl
          ⟨D, .primitive (.ret (.read (some .leaf)) []) resume, k⟩).map
          (fun q => (q.1.val, q.2)) = some (16, rhpSRight D f (rhpUnaryOf y) (rhpUnaryOf xz) k) := rfl
      apply rhpRRuns_mono (rhpRRuns_trans hp (rhpRRuns_control hc))
      simp only [rhpSInspectBudget, ha]; omega
    | stem a =>
      have hq : answer = none := by simpa [r15HeapKRoot, ha] using hK.symm
      subst answer
      have hc : (rhpRControl
          ⟨D, .primitive (.ret (.read (some (rhpCellOf (.stem a)))) []) resume, k⟩).map
          (fun q => (q.1.val, q.2)) = some (16, rhpSRight D f (rhpUnaryOf y) (rhpUnaryOf xz) k) := rfl
      apply rhpRRuns_mono (rhpRRuns_trans hp (rhpRRuns_control hc))
      simp only [rhpSInspectBudget, ha]; omega
    | fork u v =>
      let next := rhpRResume.sInspectLeft f (rhpUnaryOf y) (rhpUnaryOf xz) (rhpUnaryOf v)
      have h1 : (rhpRControl
          ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) []) resume, k⟩).map
          (fun q => (q.1.val, q.2)) = some (0,
            ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf u) []) next, k⟩) := rfl
      cases hu : r15HeapLookup S.store u with
      | none => simp [r15HeapKRoot, ha, hu] at hK
      | some head =>
        have hreadU : (r15HeapRead S.store u).1 = some head := hu
        have hU := rhpRRuns_primitive
          (by simpa only [hreadU, Option.map_some] using rhpRead_runs S.store u []) D next k
        have hs := rhpRRuns_trans (rhpRRuns_trans hp (rhpRRuns_control h1)) hU
        have hbudget : rhpSInspectBudget S.store xz =
            (r15HeapRead S.store xz).2 + (r15HeapRead S.store u).2 + 3 := by
          simp only [rhpSInspectBudget, ha, Nat.add_assoc]
        cases head with
        | leaf =>
          have hq : answer = some v := by simpa [r15HeapKRoot, ha, hu] using hK.symm
          subst answer
          have hc : (rhpRControl
              ⟨D, .primitive (.ret (.read (some .leaf)) []) next, k⟩).map
              (fun q => (q.1.val, q.2)) = some (0, ⟨D, .record f (rhpUnaryOf v), k⟩) := rfl
          apply rhpRRuns_mono (rhpRRuns_trans hs (rhpRRuns_control hc))
          rw [hbudget]
          omega
        | stem a =>
          have hq : answer = none := by simpa [r15HeapKRoot, ha, hu] using hK.symm
          subst answer
          have hc : (rhpRControl
              ⟨D, .primitive (.ret (.read (some (rhpCellOf (.stem a)))) []) next, k⟩).map
              (fun q => (q.1.val, q.2)) = some (16, rhpSRight D f (rhpUnaryOf y) (rhpUnaryOf xz) k) := rfl
          apply rhpRRuns_mono (rhpRRuns_trans hs (rhpRRuns_control hc))
          rw [hbudget]
          omega
        | fork a b =>
          have hq : answer = none := by simpa [r15HeapKRoot, ha, hu] using hK.symm
          subst answer
          have hc : (rhpRControl
              ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork a b)))) []) next, k⟩).map
              (fun q => (q.1.val, q.2)) = some (16, rhpSRight D f (rhpUnaryOf y) (rhpUnaryOf xz) k) := rfl
          apply rhpRRuns_mono (rhpRRuns_trans hs (rhpRRuns_control hc))
          rw [hbudget]
          omega

/-- The right S result remains in an explicit second held-root slot during
the final application, even when it aliases the held left result. -/
theorem rhpRSApply_enter (D : rhpRuntime) (f : rhpCall) (xz yz : rhpUnary) (k : rhpRStack) :
    rhpRExec ⟨D, .returning yz, .sRight f xz :: k⟩ 1 16
      ⟨D, .start (rhpChild f .app xz yz), .sApply f xz yz :: k⟩ :=
  rhpRExec_one (.control (by rfl))

theorem rhpRTApply_enter (D : rhpRuntime) (f : rhpCall) (yz t : rhpUnary) (k : rhpRStack) :
    rhpRExec ⟨D, .returning yz, .tLeft f t :: k⟩ 1 16
      ⟨D, .start (rhpChild f .app yz t), .tRight f yz :: k⟩ :=
  rhpRExec_one (.control (by rfl))

end Tree
end TreeCalculus
