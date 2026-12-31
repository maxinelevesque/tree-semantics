/-
# Nonempty budget regions and conclusion-size refusal

The simulator stores its budget in unary. Above the explicit proof-output
ceiling, the cooperation query cannot be produced by any proof within the
fixed proof budget. This is a syntactic output-size argument and does not
assume soundness. At proof budget zero an explicit simulation budget funds
the original FairBot, giving an inhabited copying region.

* **`gsc14FB_large_code`**, **`gsc14PB_large_code`**: if
  `gsc14Out gpbAx.size k ≤ b`, FairBot and PrudentBot defect against
  `garGS d b`.
* **`gsc14FB_zero_copy`**: for every `d` and every
  `b ≥ gsc14ZeroBudget`, the original FairBot with proof budget zero and
  its grounded simulator both answer `ff`.

Not proved here. A funded simulation bound for arbitrary positive proof
budgets, exact crossover, and monotonicity as the simulator code varies
are not asserted.
-/
import TreeCalculus.GatSearchClosedOutput
import TreeCalculus.GatSearchUpperArena
import TreeCalculus.GatArenaTable

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000

theorem gsc14Query_unprovable (Ax d X r : Tree) (k b : Nat)
    (hb : gsc14Out Ax.size k ≤ b) :
    ¬ gpwPrv Ax k (gpwEv (garGS d b) X r) := by
  rintro ⟨t, c, ht, hc⟩
  have ho := gsc14Closed_conclusion ht hc
  have hg := garGS_size d b
  simp only [gpwEv, Tree.size] at ho
  omega

theorem gsc14FB_large_code (d : Tree) (k b : Nat)
    (hb : gsc14Out gpbAx.size k ≤ b) :
    Tree.Eval (gpbFB k) (garGS d b) Tree.ff := by
  exact (gpbFB_defect_iff k _).2 (gsc14Query_unprovable gpbAx d _ Tree.tt k b hb)

theorem gsc14PB_large_code (d : Tree) (k k' K b : Nat)
    (hb : gsc14Out gpbAx.size k ≤ b) :
    Tree.Eval (gpbP k k' K) (garGS d b) Tree.ff := by
  apply (gpbP_defect_iff k k' K _).2
  intro hp
  exact gsc14Query_unprovable gpbAx d _ Tree.tt k b hb hp.1

/-- The original search's explicit bound at budget zero, in arithmetic. -/
def gsc14ZeroBudget : Nat :=
  gfbNQ gpwSearchT gpbAx 0 + 437 * (100 * ((gpwN 0).size+1) + 3000) + 20

theorem gsc14ZeroBound (Y : Tree) : gsuFBBound gpbAx 0 Y = gsc14ZeroBudget := by
  have h : gsuSearchBound gpbAx (gpwN 0) (gpwEv Y (gfbFOf gpwSearchT gpbAx 0) Tree.tt)+2 =
      437*(100*((gpwN 0).size+1)+3000)+20 := by
    simp only [gsuSearchBound,gsuAllCost,gsuAnyCost,gsuCount,
      gpwN,gpwNf,gpwVal,Tree.gcSz,Tree.size]
  exact (Nat.add_assoc _ _ _).trans
    ((congrArg (fun n => gfbNQ gpwSearchT gpbAx 0+n) h).trans (Nat.add_assoc _ _ _).symm)

theorem gsc14FB_zero_defect (Y : Tree) : Tree.Eval (gpbFB 0) Y Tree.ff := by
  apply (gpbFB_defect_iff 0 Y).2
  rintro ⟨t, c, ht, hc⟩
  have hs := gpwR_size ht rfl
  have hp := gsc14Size_pos t
  omega

theorem gsc14FB_zero_copy (d : Tree) (b : Nat) (hb : gsc14ZeroBudget ≤ b) :
    Tree.Eval (gpbFB 0) (garGS d b) Tree.ff ∧
    Tree.Eval (garGS d b) (gpbFB 0) Tree.ff := by
  have hf := gsc14FB_zero_defect (garGS d b)
  refine ⟨hf, gsuGS_FB_copy d b 0 ?_ hf⟩
  simpa only [gsc14ZeroBound] using hb

/-- An explicit inhabited end-to-end game, with no self-referential budget. -/
theorem gsc14FB_zero_example :
    Tree.Eval (gpbFB 0) (garGS Tree.tt gsc14ZeroBudget) Tree.ff ∧
    Tree.Eval (garGS Tree.tt gsc14ZeroBudget) (gpbFB 0) Tree.ff :=
  gsc14FB_zero_copy Tree.tt gsc14ZeroBudget (Nat.le_refl _)

/-- An explicit inhabited lower timeout/cooperation window from the arena. -/
theorem gsc14Low_region :
    let k := max gpbThr (2*(4004*garBlo+4*garX.size+10000))
    Tree.Eval (gpbFB k) (garGS Tree.tt garBlo) Tree.tt ∧
    Tree.Eval (garGS Tree.tt garBlo) (gpbFB k) Tree.tt := by
  dsimp
  have hk : gpbThr ≤ max gpbThr (2*(4004*garBlo+4*garX.size+10000)) := Nat.le_max_left _ _
  have hw : GarWin garBlo (max gpbThr (2*(4004*garBlo+4*garX.size+10000))) :=
    garWin_ex _ (Nat.le_max_right _ _)
  refine ⟨garFB_GS _ _ hk hw, ?_⟩
  have hto : ∀ r j, Tree.EvalC (gpbFB (max gpbThr (2*(4004*garBlo+4*garX.size+10000))))
      (garGS Tree.tt garBlo) r j → garBlo < j := by
    intro r j h
    have hc := garFB_cost _ h
    dsimp [GarWin] at hw
    omega
  obtain ⟨n, hn, _, _⟩ := garGS_default hto
  exact hn.eval

end Gat
end TreeCalculus
