/-
# An actual advancing sequence inside a finite complete-register bound

**qtm14SeqMiddle** is the intermediate dispatch state of the concrete
stem-then-stem program. **qtm14SeqBound_edge1**, **qtm14SeqBound_edge2**
certify both actual endpoint-guarded transitions, and
**qtm14SeqBound_distinct** distinguishes their endpoints.

Not proved here. The finite parked permutation and its noninvolutive
execution are packaged in the Mathlib bridge; this file contains the
actual bounded transitions, not a detached graph-completion example.
-/
import TreeCalculus.QTreeMachineCode

namespace TreeCalculus
namespace Gat

open Tree

def qtm14SeqMiddle : qtm14Cfg :=
  .run false ⟨.enter, qtm14Stem, .leaf, [.seqA qtm14Stem]⟩

theorem qtm14SeqStart_bound : qtm14CfgBound 128 qtm14SeqStart := by decide

theorem qtm14SeqMiddle_bound : qtm14CfgBound 128 qtm14SeqMiddle := by decide

theorem qtm14SeqSecond_bound : qtm14CfgBound 128 qtm14SeqSecond := by decide

def qtm14SeqBoundStart : {c // qtm14CfgBound 128 c} := ⟨qtm14SeqStart, qtm14SeqStart_bound⟩

def qtm14SeqBoundMiddle : {c // qtm14CfgBound 128 c} := ⟨qtm14SeqMiddle, qtm14SeqMiddle_bound⟩

def qtm14SeqBoundSecond : {c // qtm14CfgBound 128 c} := ⟨qtm14SeqSecond, qtm14SeqSecond_bound⟩

theorem qtm14SeqBound_edge1 :
    qtm14BoundStep (qtm14CfgBound 128) qtm14SeqBoundStart = some qtm14SeqBoundMiddle := by decide

theorem qtm14SeqBound_edge2 :
    qtm14BoundStep (qtm14CfgBound 128) qtm14SeqBoundMiddle = some qtm14SeqBoundSecond := by decide

theorem qtm14SeqBound_distinct : qtm14SeqBoundSecond ≠ qtm14SeqBoundStart := by decide

end Gat
end TreeCalculus
