/-
# PrudentBot's running time from two search bounds

PrudentBot performs one search and, if it succeeds, a second search. Both
query builders have fixed bounds. Summing the two search bounds therefore
bounds every run, including runs that stop after the first search.

* **`gsuPB_cost`** bounds every counted run of `gpbP k k' K` by the explicit
  expression `gsuPBBound k k' K Y`.

Not proved here. The expression can be prohibitively expensive to evaluate;
it is not a simplified bound in the input sizes or an exact crossover for the
simulator in the arena.
-/
import TreeCalculus.GatSearchUpperBound
import TreeCalculus.GatPrudentBot

namespace TreeCalculus
namespace Gat

def gsuPBBound (k k' K : Nat) (Y : Tree) : Nat :=
  gsuSearchBound gpbAx (gpwN k) (gpwEv Y (gpbP k k' K) Tree.tt) +
  gsuSearchBound gpbAx (gpwN k') (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff)) + 4000

theorem gsuPB_cost (k k' K : Nat) {Y r : Tree} {m : Nat}
    (h : Tree.EvalC (gpbP k k' K) Y r m) : m ≤ gsuPBBound k k' K Y := by
  unfold gpbP gpbPBOf at h
  cases h with
  | s h1 h2 h3 =>
    unfold gpbP1 gfbComp at h1
    cases h1 with
    | s h4 h5 h6 =>
      unfold gpbC1 gfbComp at h5
      cases h5 with
      | s h7 h8 h9 =>
        cases h4
        cases h7
        obtain ⟨ei, hi⟩ := Tree.EvalC.det h2 (gpbI_run Y)
        rw [ei] at h3
        obtain ⟨n, hn, hq⟩ := gpbQ1_run gpwSearchT gpbAx k k' K Y
        obtain ⟨e, he⟩ := Tree.EvalC.det h8 hq
        subst e
        have hs1 := gsuSearch_cost h9
        by_cases hp : gpwPrv gpbAx (gpwVal (gpwN k))
            (gpwEv Y (gpbP k k' K) Tree.tt)
        · have hf := gpwSearchT_tt.2 hp
          have er := Tree.Eval.det h9.eval hf
          subst er
          have ed := Tree.EvalC.det h6 (gpbD_tt gpwSearchT gpbAx k' K)
          obtain ⟨ed1, ed2⟩ := ed
          subst ed1
          unfold gpbC2 gfbComp at h3
          cases h3 with
          | s h10 h11 h12 =>
            cases h10
            obtain ⟨n2, hn2, hq2⟩ := gpbQ2_run gpbAx k' K Y
            obtain ⟨e2, he2⟩ := Tree.EvalC.det h11 hq2
            subst e2
            have hs2 := gsuSearch_cost h12
            simp only [gsuPBBound, gpbP]
            omega
        · have hf := gpwSearchT_ff.2 hp
          have er := Tree.Eval.det h9.eval hf
          subst er
          have ed := Tree.EvalC.det h6 (gpbD_ff gpwSearchT gpbAx k' K)
          obtain ⟨ed1, ed2⟩ := ed
          subst ed1
          cases h3
          simp only [gsuPBBound, gpbP]
          omega

end Gat
end TreeCalculus
