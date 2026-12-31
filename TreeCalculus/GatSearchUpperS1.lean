/-
# Bounded consistency by the explicit search bound

The existing `S₁` consistency proof runs proof search. Substituting the total
cost expression for that search yields a numerical proof-grade bound. The
expression can be prohibitively expensive to evaluate and still contains the
large height-bounded candidate enumeration.

* **`gsuS1_con`**: `S₁` proves `Con_K` within `gsuS1ConBound K`.

Not proved here. This is not an efficient threshold or a size-only closed
form, nor a bound on the smallest proof of `Con_K`.
-/
import TreeCalculus.GatSearchUpperBound
import TreeCalculus.GatBoundConS1

namespace TreeCalculus
namespace Gat

def gsuS1ConBound (K : Nat) : Nat :=
  gsuSearchBound gpbAx (gpwN K) .leaf + 10 * gpwSearchT.size +
    10 * gpbAx.size + 20 * gpwB K + 60000

theorem gsuS1_con (K : Nat) : gpwPrv gpbAx (gsuS1ConBound K) (gpbCon K) := by
  obtain ⟨n, hn, hp⟩ := gbkS1_con_run K
  have hn' : Tree.EvalC gpwSearchT (.fork gpbAx (.fork (gpwN K) .leaf)) Tree.ff n := by
    simpa only [gfbQuery] using hn
  have hb := gsuSearch_cost hn'
  apply gpwPrv_mono _ hp
  simp only [gsuS1ConBound]
  omega

end Gat
end TreeCalculus
