/-
# The real tree implementation of the published linear store interface

This instantiates the existing explicit first-order compiler, rather than
postulating a table oracle. The input includes the entire encoded sentence
store and the canonical unary reference. Failed lookup returns leaf; successful
lookup returns stem(sentence). Parsing a noncanonical reference remains the
outer DAG checker's responsibility.

Not proved here. This compiles the lookup subunit, not the entire DAG checker.
The bound `r15DagLookup_work` counts store cells, not this compiled tree's EvalC
steps. A full compiler-cost refinement is a remaining obligation.
-/
import TreeCalculus.GatDag15
import TreeCalculus.GatProvLobXProg

namespace TreeCalculus
namespace Gat

def r15DagStoreCode : r15DagStore → Tree
  | [] => .leaf
  | s :: ss => .fork s (r15DagStoreCode ss)

theorem r15DagStoreCode_nth (s : r15DagStore) (i : Nat) :
    gpwNth (r15DagStoreCode s) i = r15DagLookup s i := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

@[simp] theorem r15DagIndex_fuel (i : Nat) : gpwFuel (r15DagIndex i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [r15DagIndex, gpwFuel, ih]

/-- Actual closed tree code for charged linear lookup, not a semantic constant. -/
def r15DagLookupT : Tree := Tree.fxEntry gpwProg 8

theorem r15DagLookupT_run (s : r15DagStore) (i : Nat) :
    Tree.Eval r15DagLookupT (.fork (r15DagStoreCode s) (r15DagIndex i))
      (gtOpt id (r15DagLookup s i)) := by
  have hr := gpwNth_run (r15DagStoreCode s) (r15DagIndex i)
  rw [r15DagIndex_fuel, r15DagStoreCode_nth] at hr
  exact ((Tree.fxCompile_exact gpwProg gpwProg_wf
    (f := 8) (body := gpwNthF) rfl).2 _ _).1 hr

theorem r15DagLookupT_exact {s : r15DagStore} {i : Nat} {r : Tree}
    (h : Tree.Eval r15DagLookupT (.fork (r15DagStoreCode s) (r15DagIndex i)) r) :
    r = gtOpt id (r15DagLookup s i) := Tree.Eval.det h (r15DagLookupT_run s i)

/-- Actual runtime rejection of a forward/out-of-range canonical reference. -/
theorem r15DagLookupT_reject (s : r15DagStore) (i : Nat) (hi : s.length ≤ i) :
    Tree.Eval r15DagLookupT (.fork (r15DagStoreCode s) (r15DagIndex i)) .leaf := by
  have h := r15DagLookupT_run s i
  simpa [r15DagLookup_out_of_range s i hi, gtOpt] using h

theorem r15DagLookupT_prefix_sound {Ax : Tree} {s : r15DagStore}
    (hs : r15DagStoreOK Ax s) {i : Nat} {a : Tree}
    (h : Tree.Eval r15DagLookupT (.fork (r15DagStoreCode s) (r15DagIndex i)) (.stem a)) :
    grc14DagTrue Ax a := by
  have he := r15DagLookupT_exact h
  cases hr : r15DagLookup s i with
  | none => simp [hr, gtOpt] at he
  | some b =>
    simp only [hr, gtOpt, id_eq, Tree.stem.injEq] at he
    subst a
    exact hs b (r15DagLookup_mem hr)

end Gat
end TreeCalculus
