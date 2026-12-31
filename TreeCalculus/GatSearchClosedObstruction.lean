/-
# Why the old simulator budget inequality cannot fund ordinary FairBot

The old ceiling charges acceptance equality by the target's size, even on a
fixed tiny valid K certificate. Once that certificate lies in the search
list, the old bound exceeds every unary simulator budget. This is an
obstruction to that numerical upper-bound premise, not a nontermination or
runtime lower bound for FairBot.

* **`gsc14Old_budget_obstruction`**: for every `k≥5`, axiom tree `A`, default
  `d` and simulator budget `b`, `b < gsuFBBound A k (garGS d b)`.

Not proved here. No impossibility of funding the actual simulator follows;
`gsc14FB_funded` supplies explicit funded budgets for the original bots.
-/
import TreeCalculus.GatSearchClosedFunded
import TreeCalculus.GatSearchClosedMonotone

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gsc14Old_budget_obstruction (A d : Tree) (k b : Nat) (hk : 5≤k) :
    b < gsuFBBound A k (garGS d b) := by
  let t := gpwPK .leaf .leaf
  let s := gpwEv (garGS d b) (gfbFOf gpwSearchT A k) Tree.tt
  have ht : t ∈ gpwAll k := gpwAll_complete k t (by simp only [t,gpwPK,Tree.size]; omega)
  have hshape : gpwChkT A .leaf t = .stem (.fork (gpwImp .leaf (gpwImp .leaf .leaf)) (gpwSizeB t)) := rfl
  have hc : 40*s.size ≤ gsuAccCost A (gpwN k) t s := by
    simp only [gsuAccCost,hshape,gsuAccExtra,gsc14Sz]
    omega
  have hm := gsuMaxCost_mem A (gpwN k) s (gpwAll k) t ht
  have hn : 1≤gsuCount k := by
    have hi := gsc14Count_mono (show 1≤k by omega)
    simpa only [gsuCount] using hi
  have ha : gsuMaxCost A (gpwN k) s (gpwAll k) ≤
      gsuAnyCost (gsuMaxCost A (gpwN k) s (gpwAll k)) (gsuCount k) := by
    rw [gsc14Any_formula]
    have hp := Nat.le_mul_of_pos_left
      (gsuMaxCost A (gpwN k) s (gpwAll k)+1000) hn
    omega
  have hs : b<s.size := by
    have hg := garGS_size d b
    simp only [s,gpwEv,Tree.size]
    omega
  have hsearch : s.size < gsuSearchBound A (gpwN k) s := by
    simp only [gsuSearchBound,gpwVal_N]
    omega
  have hh := Nat.lt_trans hs hsearch
  change b < gfbNQ gpwSearchT A k+gsuSearchBound A (gpwN k) s+2
  omega

end Gat
end TreeCalculus
