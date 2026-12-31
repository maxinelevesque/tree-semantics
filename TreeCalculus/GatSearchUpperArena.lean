/-
# A sufficient simulation budget for FairBot

When a simulator's budget dominates the explicit bound on FairBot's run
against that simulator, the simulator copies FairBot's actual answer. The
bound depends on the simulator code, hence on its budget; no existence of a
budget satisfying this inequality is asserted.

* **`gsuGS_FB_copy`**, **`gsuGS_PB_copy`**: under the stated budget
  inequalities, the simulator copies the corresponding bot's answer.

Not proved here. `GatSearchClosedObstruction` proves this old FairBot funding
condition impossible for k >= 5. `GatSearchClosedFunded` uses a different,
target-independent bound to give explicit funded regions. The exact
crossover and the arena table at all budgets remain open.
-/
import TreeCalculus.GatSearchUpperBot
import TreeCalculus.GatSearchUpperPrudent
import TreeCalculus.GatArenaBots

namespace TreeCalculus
namespace Gat

theorem gsuGS_FB_copy (d : Tree) (b k : Nat) {r : Tree}
    (hb : gsuFBBound gpbAx k (garGS d b) ≤ b)
    (hf : Tree.Eval (gpbFB k) (garGS d b) r) :
    Tree.Eval (garGS d b) (gpbFB k) r := by
  obtain ⟨j, hj⟩ := hf.cost
  have hc := gsuFB_cost gpbAx k hj
  obtain ⟨_, hs, _, _⟩ := garGS_copy hj (by omega)
  exact hs.eval

theorem gsuGS_PB_copy (d : Tree) (b k k' K : Nat) {r : Tree}
    (hb : gsuPBBound k k' K (garGS d b) ≤ b)
    (hf : Tree.Eval (gpbP k k' K) (garGS d b) r) :
    Tree.Eval (garGS d b) (gpbP k k' K) r := by
  obtain ⟨j, hj⟩ := hf.cost
  have hc := gsuPB_cost k k' K hj
  obtain ⟨_, hs, _, _⟩ := garGS_copy hj (by omega)
  exact hs.eval

end Gat
end TreeCalculus
