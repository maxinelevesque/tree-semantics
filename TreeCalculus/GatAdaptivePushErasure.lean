/-
# Inhabited erasure controls at the declared decision interface

The code-free chooser receives the complete common initial receiver state
and the complete controller answer (state, payload, reached history). It does
not receive raw opponent code, an endpoint identity tree containing that code,
private interpreter work, or a pre-erasure wire. Both actual compiled erased
controller executions return exactly the same answer and reported hit cost.
Every deterministic chooser of the two admitted programs then fails one task.

Not proved here. This is not impossibility for policies allowed to inspect
the opponent bytes or receipt metadata containing those bytes. The native
admission driver records such metadata AFTER observation selection; it is
not supplied to this chooser. Equal returned answers do not assert equal
interpreter running costs or physical timing.
-/
import TreeCalculus.GatAdaptivePushEpisode

namespace TreeCalculus
namespace Gat

def gapErasedProbeSpec : r15LoopSpec := {gapProbeSpec with view := r15LoopEraseData}

def gapErasedAnswer (budget : Nat) : r15LoopAnswer := gapProbeAnswer budget .leaf

theorem gapErased_source (payload A : Tree) (budget fuel : Nat) (hb : 1 ≤ budget) :
    r15LoopSource gapErasedProbeSpec (.fork .leaf payload) A (fuel+1)
      (.fork (Tree.num budget) .leaf) = gapErasedAnswer budget := by
  have ho := gac14Observe_hit.2 ⟨Tree.EvalC.k payload A,hb⟩
  have hbudget : r15LoopBudget gapErasedProbeSpec (.fork (Tree.num budget) .leaf) = budget := by
    change gac14Unary (Tree.num budget) = budget
    exact gac14Unary_num budget
  have hreceive : r15LoopReceive gapErasedProbeSpec (.fork .leaf payload) A budget =
      .fork .leaf (Tree.num 1) := by
    change gac14DataEval r15LoopEraseData
      (r15LoopStore (gac14ObsCode (gac14Observe budget (.fork .leaf payload) A))) = _
    rw [ho]
    rfl
  unfold r15LoopSource
  rw [r15LoopRun,hbudget,hreceive]
  rfl

theorem gapErased_compiled (s : gapState) (bit : Bool) (fuel : Nat) :
    Tree.EvalC (r15LoopCompile gapErasedProbeSpec)
      (r15LoopInput (gapSignal bit) (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf))
      (r15LoopAnswerCode (gapErasedAnswer (s.epoch+1)))
      (r15LoopW gapErasedProbeSpec (gapSignal bit) (r15LoopCompile gapErasedProbeSpec)
        (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)+1942) := by
  have h := r15LoopForward gapErasedProbeSpec (gapSignal bit) (fuel+1)
    (.fork (Tree.num (s.epoch+1)) .leaf)
  simp only [gapSignal] at h
  rw [gapErased_source (gapPayload bit) _ (s.epoch+1) fuel (by omega)] at h
  exact h

/-- Both worlds are operationally inhabited, share ALL chooser inputs, and
retain the exact successful opponent charge one in their reached histories. -/
theorem gapErased_no_policy (choose : gapState → r15LoopAnswer → Bool)
    (s : gapState) (fuel : Nat) :
    ¬ (Tree.Eval (r15LoopCapability (choose s
          (r15LoopSource gapErasedProbeSpec (gapSignal false) (r15LoopCompile gapErasedProbeSpec)
            (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)))) r15LoopTarget (gtBool false) ∧
       Tree.Eval (r15LoopCapability (choose s
          (r15LoopSource gapErasedProbeSpec (gapSignal true) (r15LoopCompile gapErasedProbeSpec)
            (fuel+1) (.fork (Tree.num (s.epoch+1)) .leaf)))) r15LoopTarget (gtBool true)) := by
  simp only [gapSignal]
  rw [gapErased_source (gapPayload false) _ (s.epoch+1) fuel (by omega),
    gapErased_source (gapPayload true) _ (s.epoch+1) fuel (by omega)]
  rintro ⟨h0,h1⟩
  have he := Tree.Eval.det h0 h1
  cases he

end Gat
end TreeCalculus
