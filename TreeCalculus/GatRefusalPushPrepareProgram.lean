/-
# Actual preparation program for the frozen producer input

Entries 29--37 extend the exact existing program:
bit-bound arithmetic, binary multiplication, grade construction, diagonal
closure serialization, old suffix serialization, witness construction,
stored-size j computation, and the minimal-input entry. No old proof search
or oracle provides any of the prepared witnesses.

Not proved here: physical allocation/output bytes, original-S1 reflection,
or runtime feasibility within the proof-storage budget. See PrepareCost.
-/
import TreeCalculus.GatRefusalPushPrepare

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def grpBitBoundF : Tree.FO :=
  (.case (.var 0) (.stem .leaf) (.call 1 (.call 1 (.call 29 (.var 0)))) (.call 1 (.call 1 (.call 29 (.var 0)))))

def grpBinaryMulF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.call 2 (.fork (.var 2) (.fork .leaf (.call 30 (.fork (.var 2) (.var 0)))))) (.fork .leaf (.call 30 (.fork (.var 3) (.var 0))))))

def grpGradeNumeralF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 21 (.call 2 (.fork (.call 2 (.fork (.call 2 (.fork (.call 21 (.var 3)) (.call 30 (.fork (.call 3 (.var 0)) (.fork .leaf (.fork .leaf (.stem (.stem (.stem (.stem (.fork .leaf (.stem (.fork .leaf (.stem .leaf)))))))))))))) (.call 30 (.fork (.call 29 (.call 21 (.var 1))) (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.stem (.fork .leaf (.fork .leaf (.stem (.stem .leaf)))))))))))))) (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.stem (.fork .leaf (.fork .leaf (.fork .leaf (.stem (.stem (.stem (.fork .leaf (.fork .leaf (.stem .leaf))))))))))))))))))))

def grpDiagonalTreeF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf .leaf))) (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf (.stem (.stem .leaf))))) (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf (.var 1)))) (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork (.stem (.stem .leaf)) .leaf))) (.fork (.stem (.stem .leaf)) .leaf)))))) (.fork .leaf (.var 0)))))

def grpOldSuffixF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.stem (.stem .leaf)) (.fork (.fork (.stem (.stem .leaf)) (.fork (.fork (.stem .leaf) (.fork (.fork .leaf (.fork (.var 3) (.var 1))) (.fork (.fork .leaf (.fork (.var 5) (.var 3))) (.fork .leaf (.fork (.var 5) (.var 1)))))) (.fork (.stem (.stem .leaf)) (.fork (.fork (.stem (.stem .leaf)) (.fork (.fork (.stem .leaf) (.fork (.fork .leaf (.fork (.var 3) (.var 1))) (.fork (.fork .leaf (.fork (.var 5) (.fork .leaf (.fork (.var 3) (.var 1))))) (.fork .leaf (.fork (.fork .leaf (.fork (.var 5) (.var 3))) (.fork .leaf (.fork (.var 5) (.var 1)))))))) (.fork (.stem (.stem .leaf)) (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.var 5) (.fork .leaf (.fork (.var 3) (.var 1))))) (.fork .leaf (.fork (.fork .leaf (.fork (.var 5) (.var 3))) (.fork .leaf (.fork (.var 5) (.var 1))))))) (.fork .leaf (.fork (.var 3) (.var 1))))) (.fork (.stem .leaf) (.fork (.var 5) (.fork (.var 3) (.var 1)))))))) (.fork .leaf (.fork (.fork .leaf (.fork (.var 3) (.var 1))) (.var 5))))))) (.fork (.stem (.stem .leaf)) (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.var 5) (.var 3))) (.fork .leaf (.fork (.var 3) (.var 1))))) (.var 0))))))))

def grpPrepareWitnessesF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 35 (.fork (.var 7) (.fork (.var 5) (.fork (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.var 3))) (.fork (.var 3) (.fork (.var 1) (.fork (.call 33 (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.var 3)))) .leaf))) (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.fork (.var 3) (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork (.var 7) (.fork (.fork (.stem .leaf) (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.var 3)))) .leaf)) (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))))))))))))))))))))))))))) (.fork (.var 0) (.var 0)))))))))) (.call 33 (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.var 3)))) .leaf))) (.fork (.var 3) (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork (.var 7) (.fork (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))))))))))))))))))))))))))))))))) (.fork (.var 0) (.var 0))) (.fork (.stem .leaf) (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 7) (.fork (.var 0) (.var 0)))) (.var 3)))) .leaf))))))))))))))))))))

def grpPrepareFinishF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.var 11) (.fork (.var 9) (.fork (.call 21 (.call 2 (.fork (.call 2 (.fork (.call 2 (.fork (.var 11) (.call 3 (.var 1)))) (.call 3 (.var 11)))) (.stem (.stem (.stem .leaf)))))) (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.var 0))))))))))))))

def grpPrepareDiagonalF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 34 (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.call 32 (.fork (.var 5) (.var 1)))))))))))

def grpPrepareF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 36 (.fork (.call 31 (.fork (.var 5) (.fork (.var 3) (.var 1)))) (.fork (.call 21 (.var 3)) (.fork (.var 1) (.var 0))))))))

def grpPreparationProgram : List Tree.FO := r15RefRecursiveProgram ++
  [grpBitBoundF, grpBinaryMulF, grpGradeNumeralF, grpDiagonalTreeF, grpOldSuffixF,
    grpPrepareWitnessesF, grpPrepareFinishF, grpPrepareDiagonalF, grpPrepareF]

def grpPreparer : Tree := Tree.fxEntry grpPreparationProgram 37

theorem grpPreparationBase_agree {f : Nat} {b : Tree.FO}
    (h : r15RefRecursiveProgram[f]? = some b) : grpPreparationProgram[f]? = some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold grpPreparationProgram
  rw [List.getElem?_append_left hf]
  exact h

/-- Every old arithmetic/normalization step retains its original node cost. -/
theorem grpPreparationBase_cost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe r15RefRecursiveProgram env e r k) :
    Tree.gcRunLe grpPreparationProgram env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (grpPreparationBase_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

theorem grpPreparationProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    grpPreparationProgram[f]? = some body → Tree.gcVarsLe 50 body = true := by
  intro f body h
  have hall : grpPreparationProgram.all (Tree.gcVarsLe 50) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

end Gat
end TreeCalculus
