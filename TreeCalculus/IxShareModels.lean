/-
# Separate cost interfaces for common tree programs

**`NeedCount`** certifies a complete, garbage-free run of the N-driven
call-by-need compiler. **`NeedCount.finishing`** fixes the interaction count
of every finishing schedule. `MemoTerm` threads the existing `Tree.EvalMS`
table through strict closed terms; its count is charged cache-miss dispatches,
not lookups, constructor builds, or elapsed time.

**`heap_realizes`** implements any empty-table memo application on a canonical
addressed heap with exactly the same dispatch count. `heapObservation` runs
the actual round-15 evaluator after encoding both input trees and resetting
only its ghost trace. It reports expanded output, dispatches, charged steps,
cumulative allocated unary words, and newly allocated constructor cells.
The reset makes these evaluation-only measurements on preencoded inputs.

Not proved here. The counters have different units and are never added across
models. Input conversion and output serialization are excluded from the heap
observations, so a comparison with them is not an end-to-end runtime claim.
General need soundness, application-key memoization by nets, and a physical
implementation adequacy theorem for the heap charges remain outside this file.
-/
import TreeCalculus.IxLazySharingTowers
import TreeCalculus.IxTreeCostTerms
import TreeCalculus.ReflHeap15Complete

namespace TreeCalculus.Ix.Share

/-- A full need run, including recursive output normalization. -/
def NeedCount (s : Lazy.Syntax) (v : Tree) (n : Nat) : Prop :=
  ∃ G, Steps Lazy.Need.needTable (Lazy.Need.compileSyntax s) n G ∧
    Lazy.Need.Output G v

/-- This count describes every finishing run, not just a chosen schedule. -/
theorem NeedCount.finishing {s : Lazy.Syntax} {v : Tree} {n : Nat}
    (h : NeedCount s v n) {G : Net Lazy.Need.needSig} {k : Nat}
    (hs : Steps Lazy.Need.needTable (Lazy.Need.compileSyntax s) k G)
    (hn : Normal Lazy.Need.needTable G) : k = n := by
  obtain ⟨H, ht, ho⟩ := h
  exact (Steps.unique Lazy.Need.needTable_wellFormed Lazy.Need.needTable_deterministic
    (Lazy.Need.compileSyntax_wf s) ht (Lazy.Need.output_normal ho) hs hn).1

/-- Strict term evaluation, with the memo shared by successive applications. -/
inductive MemoTerm : TC.Tm → Tree.Memo → Tree → Nat → Tree.Memo → Prop where
  | value (v M) : MemoTerm (.value v) M v 0 M
  | app {m l M M₁ M₂ M₃ f x v nf nx na} :
      MemoTerm m M f nf M₁ → MemoTerm l M₁ x nx M₂ →
      Tree.EvalMS .app M₂ f x v na M₃ →
      MemoTerm (.app m l) M v (nf + nx + na) M₃

/-- A correct input table remains correct throughout strict term evaluation. -/
theorem MemoTerm.correct {m : TC.Tm} {M N : Tree.Memo} {v : Tree} {n : Nat}
    (h : MemoTerm m M v n N) (hm : Tree.MemoOK M) : Tree.MemoOK N := by
  induction h with
  | value => exact hm
  | app _ _ he ihf ihx => exact (he.evalD (ihx (ihf hm))).2

/-- Canonical preencoding and heap execution exist for every memo application;
the counted heap dispatches agree exactly with EvalMS, not with charged time. -/
theorem heap_realizes {f x v : Tree} {n : Nat} {M : Tree.Memo}
    (he : Tree.EvalMS .app [] f x v n M) :
    ∃ S T : Tree.r15HeapMachine, ∃ a b r : Nat,
      Tree.r15HeapModel S [] ∧ Tree.r15HeapExpand S.store a = some f ∧
      Tree.r15HeapExpand S.store b = some x ∧ S.dispatches = 0 ∧
      Tree.r15HeapRun (n + 1) .app S a b r T ∧
      Tree.r15HeapExpand T.store r = some v ∧ T.dispatches = n := by
  obtain ⟨a, U, _, hu, huc, hf, _, _⟩ :=
    Tree.r15HeapEncode_correct f {} trivial Tree.r15Heap_empty_canonical
  let U₀ : Tree.r15HeapMachine := { store := U.store }
  obtain ⟨b, V, _, hv, hvc, hx, huv, _⟩ :=
    Tree.r15HeapEncode_correct x U₀ hu huc
  let S : Tree.r15HeapMachine := { store := V.store }
  have hs : Tree.r15HeapModel S [] := ⟨hv, hvc, rfl, Tree.MemoOK.nil⟩
  have hf' : Tree.r15HeapExpand S.store a = some f :=
    Tree.r15HeapExtends_value huv hf
  obtain ⟨r, T, hr, _, hval, _, hd⟩ :=
    Tree.r15HeapEvalMS_realize he S a b hs hf' hx
  exact ⟨S, T, a, b, r, hs, hf', hx, rfl, hr, hval, by simpa [S] using hd⟩

/-- The reported fields are deliberately separate resource units. -/
structure HeapObservation where
  value : Option Tree
  dispatches : Nat
  steps : Nat
  allocatedWords : Nat
  constructorCells : Nat
  deriving DecidableEq, Repr

/-- Encode first, then measure only the actual evaluator, with empty memo. -/
def heapObservation (fuel : Nat) (f x : Tree) : Option HeapObservation := do
  let (a, U) ← Tree.r15HeapEncode f {}
  let (b, V) ← Tree.r15HeapEncode x U
  let (r, T) ← Tree.r15HeapEval fuel .app a b { V with traceRev := [] }
  return ⟨Tree.r15HeapExpand T.store r, T.dispatches,
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps T.traceRev,
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated T.traceRev,
    T.store.length - V.store.length⟩

end TreeCalculus.Ix.Share
