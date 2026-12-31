/-
# FairBot's running time from the search bound

The FairBot construction first builds its query and then runs proof search.
The query builder has an exact fixed cost; the new search bound supplies the
remaining term. The bound applies for every axiom tree, budget and opponent.

* **`gsuFB_cost`** bounds every counted run of the instantiated FairBot
  `gfbFOf gpwSearchT A k` by `gsuFBBound A k Y`.

Not proved here. The bound may be prohibitively expensive to evaluate. No
PrudentBot running-time formula or exact arena crossover is proved here.
-/
import TreeCalculus.GatSearchUpperBound
import TreeCalculus.GatFairBot

namespace TreeCalculus
namespace Gat

def gsuFBBound (A : Tree) (k : Nat) (Y : Tree) : Nat :=
  gfbNQ gpwSearchT A k +
    gsuSearchBound A (gpwN k) (gpwEv Y (gfbFOf gpwSearchT A k) Tree.tt) + 2

theorem gsuFB_cost (A : Tree) (k : Nat) {Y r : Tree} {m : Nat}
    (h : Tree.EvalC (gfbFOf gpwSearchT A k) Y r m) : m ≤ gsuFBBound A k Y := by
  unfold gfbFOf gfbComp at h
  cases h with
  | s h1 h2 h3 =>
    cases h1
    obtain ⟨e, hn⟩ := Tree.EvalC.det h2 (gfbQ_run gpwSearchT A k Y)
    subst e
    have hs := gsuSearch_cost h3
    simp only [gsuFBBound]
    omega

end Gat
end TreeCalculus
