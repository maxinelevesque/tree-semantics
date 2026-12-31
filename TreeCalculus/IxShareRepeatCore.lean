/-
# Common source and checked compiler for repeated triage applications

`Repeated.function` is S memoEx memoEx; `source` suspends its application to
leaf and `start` is the actual N-driven need compiler. **`start_wf`** proves
all substrate invariants and **`start_support`** enumerates every input agent.

Not proved here. Compilation alone is not soundness or a cost theorem. The
following finite run certificates establish this program only, not general
recursive S simulation or application-key memoization by nets.
-/
import TreeCalculus.IxShareModels

namespace TreeCalculus.Ix.Share.Repeated

/-- S with two identical, charged triage branch programs. -/
def function : Tree := .fork (.stem Tree.memoEx) Tree.memoEx
/-- Suspend the common application before the N driver demands it. -/
def source : Lazy.Syntax := .susp (Lazy.Syntax.ofTree function) .leaf
/-- The same closed source application for the strict reference evaluator. -/
def term : TC.Tm := .app (.value function) (.value .leaf)
/-- The actual new-dispatcher need compilation of this source. -/
def start : Net Lazy.Need.needSig := Lazy.Need.compileSyntax source

/-- All compiler substrate invariants hold. -/
theorem start_wf : WF start := Lazy.Need.compileSyntax_wf source

/-- Exact finite input support, independent of rewriting. -/
theorem start_support (a : Name) : (start.agents a).isSome ↔ a ∈ [(.base 0), (.base 1), (.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14)] := by
  have h := Lazy.driveSyntax_support source a
  change ((Lazy.driveSyntax source).agents a).isSome ↔ a ∈
    [.base 0, .base 1, .base 2, .base 3, .base 4, .base 5, .base 6, .base 7,
      .base 8, .base 9, .base 10, .base 11, .base 12, .base 13, .base 14] at h
  change (((Lazy.driveSyntax source).agents a).map Lazy.Need.dispatchTranslation.kind).isSome ↔ _
  cases ha : (Lazy.driveSyntax source).agents a <;> simpa [ha] using h

end TreeCalculus.Ix.Share.Repeated
