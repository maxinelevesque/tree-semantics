/-
# Explicit funded original FairBot and PrudentBot interactions

The simulation budget is an expression in fixed proof budgets, not in the
simulator's own code size. A separate proof-output ceiling excludes the
cooperation query, whose unary opponent code already exceeds that ceiling.
The original bots therefore defect, and sufficiently funded grounded
simulators copy that actual defection, for every default tree.

* **`gsc14FB_funded`**: for every `k,d`, every simulation budget at least
  `gsc14FBBudget k` yields actual `ff` answers in both directions.
* **`gsc14PB_funded`** gives the corresponding explicit PrudentBot region.

Not proved here. No global monotone crossover is claimed: increasing a
simulation budget changes the opponent program itself. The bound is an
iterated arithmetic ceiling, with no elementary classification established.
-/
import TreeCalculus.GatSearchClosedBound
import TreeCalculus.GatSearchClosedArena

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gsc14FBBound (A : Tree) (k : Nat) : Nat :=
  gfbNQ gpwSearchT A k+gsc14SearchBound A.size (gpwN k).size k+2

theorem gsc14FB_cost (A : Tree) (k : Nat) {Y r : Tree} {m : Nat}
    (h : Tree.EvalC (gfbFOf gpwSearchT A k) Y r m) : m ≤ gsc14FBBound A k := by
  unfold gfbFOf gfbComp at h
  cases h with
  | s h1 h2 h3 =>
    cases h1
    obtain ⟨e, hn⟩ := Tree.EvalC.det h2 (gfbQ_run gpwSearchT A k Y)
    subst e
    have hs := gsc14Search_cost h3
    simp only [gpwVal_N] at hs
    simp only [gsc14FBBound]
    omega

def gsc14FBBudget (k : Nat) : Nat := gsc14FBBound gpbAx k+gsc14Out gpbAx.size k

theorem gsc14FB_funded (k : Nat) (d : Tree) (b : Nat) (hb : gsc14FBBudget k ≤ b) :
    Tree.Eval (gpbFB k) (garGS d b) Tree.ff ∧ Tree.Eval (garGS d b) (gpbFB k) Tree.ff := by
  have hOut : gsc14Out gpbAx.size k ≤ b := by unfold gsc14FBBudget at hb; omega
  have hf := gsc14FB_large_code d k b hOut
  obtain ⟨j,hj⟩ := hf.cost
  have hc := gsc14FB_cost gpbAx k hj
  have hcost : j ≤ b := by unfold gsc14FBBudget at hb; omega
  obtain ⟨_,hs,_,_⟩ := garGS_copy hj hcost
  exact ⟨hf,hs.eval⟩

theorem gsc14FB_funded_example (k : Nat) :
    Tree.Eval (gpbFB k) (garGS Tree.tt (gsc14FBBudget k)) Tree.ff ∧
    Tree.Eval (garGS Tree.tt (gsc14FBBudget k)) (gpbFB k) Tree.ff :=
  gsc14FB_funded k Tree.tt (gsc14FBBudget k) (Nat.le_refl _)

def gsc14PBBound (k k' K : Nat) : Nat :=
  gsc14SearchBound gpbAx.size (gpwN k).size k+
  gsc14SearchBound gpbAx.size (gpwN k').size k'+4000

theorem gsc14PB_cost (k k' K : Nat) {Y r : Tree} {m : Nat}
    (h : Tree.EvalC (gpbP k k' K) Y r m) : m ≤ gsc14PBBound k k' K := by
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
        have hs1 := gsc14Search_cost h9
        simp only [gpwVal_N] at hs1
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
            have hs2 := gsc14Search_cost h12
            simp only [gpwVal_N] at hs2
            simp only [gsc14PBBound]
            omega
        · have hf := gpwSearchT_ff.2 hp
          have er := Tree.Eval.det h9.eval hf
          subst er
          have ed := Tree.EvalC.det h6 (gpbD_ff gpwSearchT gpbAx k' K)
          obtain ⟨ed1, ed2⟩ := ed
          subst ed1
          cases h3
          simp only [gsc14PBBound]
          omega


def gsc14PBBudget (k k' K : Nat) : Nat := gsc14PBBound k k' K+gsc14Out gpbAx.size k

theorem gsc14PB_funded (k k' K : Nat) (d : Tree) (b : Nat)
    (hb : gsc14PBBudget k k' K ≤ b) :
    Tree.Eval (gpbP k k' K) (garGS d b) Tree.ff ∧
    Tree.Eval (garGS d b) (gpbP k k' K) Tree.ff := by
  have hOut : gsc14Out gpbAx.size k ≤ b := by unfold gsc14PBBudget at hb; omega
  have hf := gsc14PB_large_code d k k' K b hOut
  obtain ⟨j,hj⟩ := hf.cost
  have hc := gsc14PB_cost k k' K hj
  have hcost : j ≤ b := by unfold gsc14PBBudget at hb; omega
  obtain ⟨_,hs,_,_⟩ := garGS_copy hj hcost
  exact ⟨hf,hs.eval⟩

theorem gsc14PB_funded_example (k k' K : Nat) :
    Tree.Eval (gpbP k k' K) (garGS Tree.tt (gsc14PBBudget k k' K)) Tree.ff ∧
    Tree.Eval (garGS Tree.tt (gsc14PBBudget k k' K)) (gpbP k k' K) Tree.ff :=
  gsc14PB_funded k k' K Tree.tt (gsc14PBBudget k k' K) (Nat.le_refl _)

/-- The same positive proof budget has inhabited low-cooperation and high-
copying-defection regions, witnessed by explicit numeric budgets. -/
theorem gsc14Arena_regions :
    let k := max gpbThr (2*(4004*garBlo+4*garX.size+10000))
    let b := gsc14FBBudget k
    garBlo < b ∧
      (Tree.Eval (gpbFB k) (garGS Tree.tt garBlo) Tree.tt ∧
        Tree.Eval (garGS Tree.tt garBlo) (gpbFB k) Tree.tt) ∧
      (Tree.Eval (gpbFB k) (garGS Tree.tt b) Tree.ff ∧
        Tree.Eval (garGS Tree.tt b) (gpbFB k) Tree.ff) := by
  dsimp
  refine ⟨?_,gsc14Low_region,gsc14FB_funded_example _⟩
  let k := max gpbThr (2*(4004*garBlo+4*garX.size+10000))
  have hk : 2*(4004*garBlo+4*garX.size+10000) ≤ k := Nat.le_max_right _ _
  have hp := gsc14Factor_pos k
  have hm : gpbAx.size+k+2 ≤ (gpbAx.size+k+2)*gsc14Factor k := Nat.le_mul_of_pos_right _ hp
  change garBlo < gsc14FBBudget k
  unfold gsc14FBBudget gsc14Out
  omega

end Gat
end TreeCalculus
