/-
# Every independently clocked source has a finite synchronized execution tree

**qtm14RunTree_exists** constructs a locally checked finite execution tree
for every typed source control point, using its strictly decreasing source
clock. **qtm14SourceRunTree_exists** specializes this to every chosen clocked
program and input; it assumes no matrix-power or denotation agreement.

Not proved here. The tree's finite full-register bound and the actual bounded
advancing matrix must still be related by the separate power induction.
An undefined edge is labelled with its actual configuration and zero source
residual; it is not replaced by an assumed successful run.
-/
import TreeCalculusMathlib.QTreeMachineRunTree
import TreeCalculusMathlib.QTreeMachineProgress

namespace TreeCalculus
namespace Gat

theorem qtm14RunTree_exists (s : qtm14QState) :
    Nonempty (qtm14RunTree s (qtm14QState_ticks s)) := by
  generalize hT : qtm14QState_ticks s = T
  induction T using Nat.strong_induction_on generalizing s with
  | h T ih =>
    cases qtm14QProgress_all s with
    | returned p x =>
      have ht : T = 1 := by simpa [qtm14QContext_ticks] using hT.symm
      subst T
      exact ⟨.returned p x⟩
    | failed s hs hz => exact ⟨.failed s T hs hz⟩
    | @plain s t h hp =>
      have he := qtm14QEdge_ticks h
      have ht : qtm14QState_ticks t < T := by omega
      rcases ih (qtm14QState_ticks t) ht t rfl with ⟨child⟩
      have hn : qtm14QState_ticks t + 1 = T := he.trans hT
      rw [← hn]
      exact ⟨.plain h hp child⟩
    | root b i r k =>
      have h0 := qtm14QEdge_ticks (qtm14QEdge.root b i false r k)
      have h1 := qtm14QEdge_ticks (qtm14QEdge.root b i true r k)
      have h0lt : qtm14QState_ticks (qtm14QDone b _ k (qtm14RootValue false r)) < T := by omega
      have h1lt : qtm14QState_ticks (qtm14QDone b _ k (qtm14RootValue true r)) < T := by omega
      rcases ih _ h0lt _ rfl with ⟨left⟩
      rcases ih _ h1lt _ rfl with ⟨right⟩
      have ht : qtm14QState_ticks (qtm14QDone b _ k (qtm14RootValue false r)) =
          qtm14QState_ticks (qtm14QDone b _ k (qtm14RootValue true r)) := by simp
      have hn : qtm14QState_ticks (qtm14QDone b _ k (qtm14RootValue false r)) + 1 = T := h0.trans hT
      rw [← hn]
      rw [← ht] at right
      exact ⟨.root b i r k left right⟩
    | phase b v k =>
      have he := qtm14QEdge_ticks (qtm14QEdge.phase b v k)
      have ht : qtm14QState_ticks (qtm14QDone b _ k v) < T := by omega
      rcases ih _ ht _ rfl with ⟨child⟩
      have hn : qtm14QState_ticks (qtm14QDone b _ k v) + 1 = T := he.trans hT
      rw [← hn]
      exact ⟨.phase b v k child⟩

theorem qtm14SourceRunTree_exists (p : qtm14TimedProg) (x : TreeCalculus.Tree) :
    Nonempty (qtm14RunTree (qtm14QCall false p (.done p) x) (p.ticks + 1)) := by
  simpa [qtm14QContext_ticks] using qtm14RunTree_exists (qtm14QCall false p (.done p) x)

end Gat
end TreeCalculus
