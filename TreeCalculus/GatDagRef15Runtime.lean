/-
# Counted compilation of the shared-prefix packet checker

UNCOMPILED round-15 checkpoint. All framed and malformed packets have a
canonical EvalC run. Its bound charges both old witness checks, construction
of the second endpoint, binary size computation, and compiler overhead.
The wrapper calls no search entry; work requested by old witnesses remains
charged by the old checker recurrence. Storage and execution are separate.

Not proved here: compilation of recursive grc14Dag tail/seal instructions,
size-only polynomial runtime, allocation, retained/live/peak storage, or
expanded proof output costs.
-/
import TreeCalculus.GatDagRef15

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- First-order implementation; the only calls are old acceptance and size. -/
def r15RefPacketF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) (.case (.call 11 (.fork (.var 13) (.fork (.var 11) (.fork (.var 5) (.var 9))))) .leaf (.call 11 (.fork (.var 14) (.fork (.call 3 (.var 4)) (.fork (.var 4) (.fork .leaf (.fork (.var 10) (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 12) (.fork (.fork .leaf (.var 10)) .leaf))) (.var 8))))))))) .leaf) .leaf .leaf) .leaf .leaf))))))))

def r15RefProgram : List Tree.FO := gpwProg ++ [r15RefPacketF]

def r15RefChecker : Tree := Tree.fxEntry r15RefProgram 21

theorem r15RefOld_agree {f : Nat} {body : Tree.FO}
    (h : gpwProg[f]? = some body) : r15RefProgram[f]? = some body := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold r15RefProgram
  rw [List.getElem?_append_left hf]
  exact h

theorem r15RefOld_cost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe r15RefProgram env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r15RefOld_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

/-- Executable structural bound. Both checks are charged even if p fails. -/
def r15RefFOCost (Ax : Tree) : Tree → Nat
  | .fork kN (.fork lam (.fork psi (.fork p (.fork q (.fork .leaf .leaf))))) =>
      gsuAccCost Ax kN p lam + gsuSizeBCost q +
        gsuAccCost Ax (gpwSizeB q) q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) + 1000
  | _ => 1000

theorem r15RefPacket_cost_valid (Ax kN lam psi p q : Tree) :
    Tree.gcRunLe r15RefProgram [.fork Ax (r15RefPacket kN lam psi p q .leaf .leaf)]
      r15RefPacketF (gtBool (r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf)))
      (r15RefFOCost Ax (r15RefPacket kN lam psi p q .leaf .leaf)) := by
  have ip := r15RefOld_cost (gsuAcc_cost Ax kN p lam)
  have iq := r15RefOld_cost
    (gsuAcc_cost Ax (gpwSizeB q) q (gpwImp lam (gpwImp (gpwQ kN lam) psi)))
  have iz := r15RefOld_cost (gsuSizeB_cost q)
  cases hp : gpwAccB Ax kN p lam <;>
    cases hq : gpwAccB Ax (gpwSizeB q) q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) <;>
    rw [hp] at ip <;> rw [hq] at iq <;>
    simp only [r15RefPacketB, r15RefPacket, hp, hq, Bool.false_and, Bool.true_and,
      r15RefFOCost] <;>
    unfold r15RefPacketF gpwImp gpwQ gpwBox at *
  all_goals
    refine Tree.gcRunLe.weaken (by
      repeat first
        | (apply Tree.gcRunLe.caseLeaf
           exact Tree.gcRunLe.call (by repeat gc_step) rfl ip)
        | (apply Tree.gcRunLe.caseStem
           exact Tree.gcRunLe.call (by repeat gc_step) rfl ip)
        | exact Tree.gcRunLe.call (by repeat gc_step) rfl iq
        | gc_step) (by omega)

/-- Complete costed execution, including framing errors and malformed refs. -/
theorem r15RefPacket_cost (Ax t : Tree) :
    Tree.gcRunLe r15RefProgram [.fork Ax t] r15RefPacketF
      (gtBool (r15RefPacketB Ax t)) (r15RefFOCost Ax t) := by
  rcases t with _ | _ | ⟨kN, _ | _ | ⟨lam, _ | _ | ⟨psi,
    _ | _ | ⟨p, _ | _ | ⟨q, _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact r15RefPacket_cost_valid Ax kN lam psi p q
    | (unfold r15RefPacketF r15RefPacketB r15RefFOCost; gc_run)

theorem r15RefProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    r15RefProgram[f]? = some body → Tree.gcVarsLe 30 body = true := by
  intro f body h
  have hall : r15RefProgram.all (Tree.gcVarsLe 30) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

/-- This is an execution bound, with a larger coefficient than storage grade. -/
def r15RefRuntime (Ax t : Tree) : Nat := 437 * r15RefFOCost Ax t + 18

theorem r15RefPacket_eval (Ax t : Tree) :
    ∃ m, Tree.EvalC r15RefChecker (.fork Ax t) (gtBool (r15RefPacketB Ax t)) m ∧
      m ≤ r15RefRuntime Ax t := by
  obtain ⟨j, w, hc, hj⟩ := (r15RefPacket_cost Ax t).toRunC
  have hw := (Tree.gcRunC_le (P := r15RefProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15RefProgram_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := r15RefProgram) (f := 21) (body := r15RefPacketF) rfl hc
  refine ⟨_, he, ?_⟩
  have hm := Nat.mul_le_mul_left 437 hj
  unfold r15RefRuntime
  omega

/-- Every actual run has the same bounded cost; the canonical run is total. -/
theorem r15RefPacket_runtime {Ax t r : Tree} {m : Nat}
    (h : Tree.EvalC r15RefChecker (.fork Ax t) r m) : m ≤ r15RefRuntime Ax t := by
  obtain ⟨n, hn, hb⟩ := r15RefPacket_eval Ax t
  have hm := (Tree.EvalC.det h hn).2
  omega

theorem r15RefPacket_tree_iff (Ax t : Tree) :
    (∃ m, Tree.EvalC r15RefChecker (.fork Ax t) Tree.tt m) ↔
      r15RefPacketB Ax t = true := by
  obtain ⟨n, hn, _⟩ := r15RefPacket_eval Ax t
  constructor
  · rintro ⟨m, hm⟩
    have he := (Tree.EvalC.det hm hn).1
    cases hb : r15RefPacketB Ax t <;> simp [hb, gtBool, Tree.tt] at he ⊢
  · intro hb
    exact ⟨n, by simpa only [hb, gtBool, Tree.tt] using hn⟩

/-- Semantic soundness of an actual accepting tree-calculus execution. -/
theorem r15RefChecker_sound {Ax kN lam psi p q : Tree} {n : Nat}
    (h : Tree.EvalC r15RefChecker
      (.fork Ax (r15RefPacket kN lam psi p q .leaf .leaf)) Tree.tt n) :
    grc14DagR Ax (r15RefExtend kN p q) psi :=
  r15RefPacket_sound ((r15RefPacket_tree_iff _ _).1 ⟨n, h⟩)

theorem r15RefChecker_true {Ax kN lam psi p q : Tree} {n : Nat}
    (hAx : grc14DagAxTrue Ax)
    (h : Tree.EvalC r15RefChecker
      (.fork Ax (r15RefPacket kN lam psi p q .leaf .leaf)) Tree.tt n) :
    grc14DagTrue Ax psi := grc14DagSound hAx (r15RefChecker_sound h)

/-- Actual cheap refusal, proved without evaluating an exhaustive search. -/
theorem r15RefPacket_refusal_eval (kN lam p q : Tree) :
    ∃ m, Tree.EvalC r15RefChecker
      (.fork gpwAx0 (r15RefPacket kN lam .leaf p q .leaf .leaf)) Tree.ff m ∧
      m ≤ r15RefRuntime gpwAx0 (r15RefPacket kN lam .leaf p q .leaf .leaf) := by
  simpa only [r15RefPacket_refusesBottom, gtBool, Tree.ff] using
    r15RefPacket_eval gpwAx0 (r15RefPacket kN lam .leaf p q .leaf .leaf)

end Gat
end TreeCalculus
