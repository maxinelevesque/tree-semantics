/-
# A size-only runtime ceiling for the concrete consistency run

The original S₁ consistency construction runs the original search on the
bottom sentence. Its concrete counted witness can now be bounded without
inspecting the search's candidates or taking a maximum of checker costs.

* **`gsc14S1_con_run`** refines `gbkS1_con_run`: its counted search witness
  has cost at most `gsc14SearchBound gpbAx.size (gpwN K).size K`.
* **`gsc14S1_con`** gives the resulting explicit S₁ proof-grade ceiling.

Not proved here. This is an iterated arithmetic upper bound, not a claim
of polynomial finite-consistency proofs or of an optimal grade.
-/
import TreeCalculus.GatSearchClosedBound
import TreeCalculus.GatBoundConS1

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gsc14S1_con_run (K : Nat) : ∃ n,
    Tree.EvalC gpwSearchT (gfbQuery gpbAx K .leaf) Tree.ff n ∧
    n ≤ gsc14SearchBound gpbAx.size (gpwN K).size K ∧
    gpwPrv gpbAx (n+10*gpwSearchT.size+10*gpbAx.size+20*gpwB K+60000) (gpbCon K) := by
  obtain ⟨n,hn,hp⟩ := gbkS1_con_run K
  have hn' : Tree.EvalC gpwSearchT (.fork gpbAx (.fork (gpwN K) .leaf)) Tree.ff n := by
    simpa only [gfbQuery] using hn
  have hb := gsc14Search_cost hn'
  simp only [gpwVal_N] at hb
  exact ⟨n,hn,hb,hp⟩

def gsc14S1ConBound (K : Nat) : Nat :=
  gsc14SearchBound gpbAx.size (gpwN K).size K+
    10*gpwSearchT.size+10*gpbAx.size+20*gpwB K+60000

theorem gsc14S1_con (K : Nat) : gpwPrv gpbAx (gsc14S1ConBound K) (gpbCon K) := by
  obtain ⟨n,_,hn,hp⟩ := gsc14S1_con_run K
  apply gpwPrv_mono _ hp
  simp only [gsc14S1ConBound]
  omega

end Gat
end TreeCalculus
