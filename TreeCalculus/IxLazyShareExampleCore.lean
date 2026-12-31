/-
# Source program and strict value of the S sharing comparison

`source` applies the S-like tree to a suspended leaf application. Its
argument is therefore a computation when S creates the sharing duplicator.
**`source_eval`** checks the strict reference evaluation and `start_wf`
establishes the common initial graph for the need and name tables.

Not proved here. This is one closed program, not general S soundness. Its
actual interaction runs and complete outputs are proved in separate modules.
-/
import TreeCalculus.IxLazyName

namespace TreeCalculus.Ix.Lazy.SharingExample

def function : Tree := .fork (.stem .leaf) .leaf
def argument : Syntax := .susp .leaf .leaf
def source : Syntax := .susp (Syntax.ofTree function) argument
def value : Tree := .fork (.stem .leaf) (.stem (.stem .leaf))
def term : TC.Tm := .app (.value function) (.app (.value .leaf) (.value .leaf))
def start : Net Need.needSig := Need.compileSyntax source

theorem source_eval : TC.EvalTm term value :=
  .app (.value _) (.app (.value _) (.value _) (.leaf _))
    (.s (.leaf _) (.leaf _) (.stem _ _))

theorem start_wf : WF start := Need.compileSyntax_wf source

theorem start_support (a : Name) : (start.agents a).isSome ↔
    a ∈ [.base 0, .base 1, .base 2, .base 3, .base 4, .base 5, .base 6, .base 7, .base 8] := by
  have h := driveSyntax_support source a
  change ((driveSyntax source).agents a).isSome ↔
    a ∈ [.base 0, .base 1, .base 2, .base 3, .base 4, .base 5, .base 6, .base 7, .base 8] at h
  change (((driveSyntax source).agents a).map Need.dispatchTranslation.kind).isSome ↔ _
  cases ha : (driveSyntax source).agents a <;> simpa [ha] using h


end TreeCalculus.Ix.Lazy.SharingExample
