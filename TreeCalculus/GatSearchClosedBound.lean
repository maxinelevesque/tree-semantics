/-
# Target-independent size-only bounds for the original proof search

The original height enumeration is preserved. Its construction and the cost
of each acceptance test are charged by natural-number expressions in input
sizes and the numeric proof budget. There is no target-size argument, finite
maximum over candidates, or evaluation of a checker result in the bound.

* **`gsc14Search_cost`**: every original `gpwSearchT` run is bounded by
  `gsc14SearchBound Ax.size kN.size (gpwVal kN)`, independently of `s`.

Not proved here. No elementary simplification of the iterated arithmetic
majorant, or runtime theorem for a replacement enumeration, is asserted.
-/
import TreeCalculus.GatSearchClosedChecker

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gsc14Dec_size : ∀ t : Tree, (gpwDec t).size ≤ t.size+1
  | .leaf => by simp [gpwDec, Tree.size]
  | .stem t => by simp only [gpwDec, Tree.size]; omega
  | .fork a t => by
    have ih := gsc14Dec_size t
    cases h : gpwZeroB t <;> simp only [gpwDec, h, Tree.size] <;> omega

theorem gsc14Dec_cost : ∀ t : Tree, gsuDecCost t ≤ 10000*4^t.size
  | .leaf => by simp [gsuDecCost, Tree.size]
  | .stem t => by
    have hp : 0 < 4^(.stem t : Tree).size := Nat.pow_pos (by omega)
    simp only [gsuDecCost]
    omega
  | .fork a t => by
    have ih := gsc14Dec_cost t
    have hl := gsc14Nat_pow t.size
    have hp : 0 < 4^t.size := Nat.pow_pos (by omega)
    have he : t.size+1 ≤ (.fork a t : Tree).size := by simp only [Tree.size]; omega
    have hm := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by omega : 0 < 4) he)
    rw [Nat.pow_succ] at hm
    simp only [gsuDecCost, gsc14Sz]
    omega

def gsc14AllBound : Nat → Nat → Nat
  | 0, Z => 100*(Z+1)+1000
  | k+1, Z => gsc14AllBound k (Z+1)+100*(Z+1)+10000*4^Z+gsuStepCost (gsuCount k)+1000

theorem gsc14All_bound : ∀ (k : Nat) (kN : Tree) (Z : Nat), gpwVal kN=k → kN.size ≤ Z →
    gsuAllCost k kN ≤ gsc14AllBound k Z
  | 0, kN, Z, _, hz => by simp only [gsuAllCost, gsc14AllBound, gsc14Sz]; omega
  | k+1, kN, Z, hv, hz => by
    have hd := gsc14Dec_size kN
    have hi := gsc14All_bound k (gpwDec kN) (Z+1) (by rw [gpwDec_val, hv]; omega) (by omega)
    have hc := gsc14Dec_cost kN
    have hp := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by omega : 0 < 4) hz)
    simp only [gsuAllCost, gsc14AllBound, gsc14Sz]
    omega

def gsc14AcceptBound (A Z N : Nat) : Nat :=
  let S := A+1+N
  let C := gsc14K S N
  let R := (gsc14CheckerCode+S+2)*2^(437*C+18)
  gsc14AcceptanceCost Z R C

theorem gsc14Accept_bound (Ax kN t s : Tree) (Z N : Nat)
    (hz : kN.size ≤ Z) (ht : t.size ≤ N) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) (gsc14AcceptBound Ax.size Z N) := by
  have hs : Ax.size+(.leaf : Tree).size+t.size ≤ Ax.size+1+N := by simp only [Tree.size]; omega
  have hc := gsc14Checker_bound Ax .leaf t (Ax.size+1+N) N hs ht
  have hr := gsc14Result_bound hs hc
  exact gsc14Acceptance Ax kN t s Z _ _ hz hr hc

def gsc14SearchBound (A Z k : Nat) : Nat :=
  437*(gsc14AllBound k Z+
    gsuAnyCost (gsc14AcceptBound A Z (gsuSize k)) (gsuCount k)+1000)+18

theorem gsc14Search_cost {Ax kN s r : Tree} {m : Nat}
    (h : Tree.EvalC gpwSearchT (.fork Ax (.fork kN s)) r m) :
    m ≤ gsc14SearchBound Ax.size kN.size (gpwVal kN) := by
  have hc : ∀ t ∈ gpwAll (gpwVal kN),
      Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
        (gtBool (gpwAccB Ax kN t s)) (gsc14AcceptBound Ax.size kN.size (gsuSize (gpwVal kN))) := by
    intro t ht
    exact gsc14Accept_bound Ax kN t s _ _ (Nat.le_refl _) (gsuAll_size _ _ ht)
  have hs := gsuSearch_tree_cost_of_check hc h
  have ha := gsc14All_bound (gpwVal kN) kN kN.size rfl (Nat.le_refl _)
  simp only [gsc14SearchBound]
  omega

end Gat
end TreeCalculus
