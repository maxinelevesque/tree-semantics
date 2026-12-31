/-
# Paid execution of the same retained-search controller

This is a task agent which runs the controller on a concrete query and ignores
its opponent argument. It is not the original FairBot or PrudentBot. The
grounded simulator must pay for that actual code, including initial store
construction; no proof/checker/runtime endpoint is a structure field.

Not proved here: an improved funded region for the original bot sources, or
a game-theoretic cooperation theorem. UNCOMPILED proof-only repair after
consolidation-09: derive the bound-four failure witness from proved exhaustion.
-/
import TreeCalculus.GatSearch15ControllerCompare
import TreeCalculus.GatArenaBots

namespace TreeCalculus
namespace Gat

def r15SearchFundedAgent (Ax kN s : Tree) (d n : Nat) : Tree :=
  gfbComp r15SearchControllerT (.fork .leaf (r15SearchControllerInput Ax kN s d n))

def r15SearchFundedBudget (Ax kN : Tree) (d n : Nat) : Nat :=
  437*r15SearchControllerBudget Ax kN d n+21

theorem r15SearchFundedAgent_run {Ax kN s r Y : Tree} {d n m : Nat}
    (h : Tree.EvalC r15SearchControllerT (r15SearchControllerInput Ax kN s d n) r m) :
    Tree.EvalC (r15SearchFundedAgent Ax kN s d n) Y r (m+3) := by
  have ha : Tree.EvalC (r15SearchFundedAgent Ax kN s d n) Y r (1+1+m+1) :=
    .s (.k _ _) (.k _ _) h
  exact ha.cast (by omega)

/-- An inhabited symbolic funded region for this same, explicitly defined code. -/
theorem r15SearchFunded_family (Ax kN s default : Tree) (d n b : Nat)
    (hk : gpwVal kN=n) (hb : r15SearchFundedBudget Ax kN d n ≤ b) : ∃ j m,
    Tree.EvalC (r15SearchFundedAgent Ax kN s d n) (garGS default b)
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d)) j ∧
    Tree.EvalC (garGS default b) (r15SearchFundedAgent Ax kN s d n)
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d)) m ∧
    j ≤ b ∧ j < m ∧ m ≤ 4000*j+2855 := by
  obtain ⟨k,hk',hc⟩ := r15SearchController_tree Ax kN s d n hk
  have ha := r15SearchFundedAgent_run (Y := garGS default b) hk'
  have hp : k+3≤b := by unfold r15SearchFundedBudget at hb; omega
  obtain ⟨m,hm,hl,hu⟩ := garGS_copy ha hp
  exact ⟨k+3,m,ha,hm,hp,hl,hu⟩

theorem r15SearchFunded_inhabited (Ax kN s default : Tree) (d n : Nat)
    (hk : gpwVal kN=n) : ∃ b j m,
    Tree.EvalC (r15SearchFundedAgent Ax kN s d n) (garGS default b)
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d)) j ∧
    Tree.EvalC (garGS default b) (r15SearchFundedAgent Ax kN s d n)
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d)) m ∧ j≤b := by
  obtain ⟨j,m,hj,hm,hb,_,_⟩ := r15SearchFunded_family Ax kN s default d n
    (r15SearchFundedBudget Ax kN d n) hk (Nat.le_refl _)
  exact ⟨_,j,m,hj,hm,hb⟩

theorem r15SearchFundedK_spec (d : Nat) :
    r15SearchControllerSpec .leaf r15SearchKTarget 4 (d+1) = (5,some (gpwPK .leaf .leaf)) := by
  have h4 : r15SearchControllerWitness .leaf r15SearchKTarget 4=none := by
    unfold r15SearchControllerWitness
    apply (r15Search_exhaustion .leaf r15SearchKTarget 4).2
    intro hp
    have hs := gpwSearch_iff.2 hp
    rw [r15SearchK_failure] at hs
    cases hs
  have h5 : r15SearchControllerWitness .leaf r15SearchKTarget 5=some (gpwPK .leaf .leaf) :=
    r15SearchK_first
  cases d <;> simp only [r15SearchControllerSpec,h4,h5]

/-- Any finite number of additional rounds still stops at the genuine 4→5 success. -/
theorem r15SearchFundedK_family (d b : Nat) (default : Tree)
    (hb : r15SearchFundedBudget .leaf (gpwN 4) (d+1) 4 ≤ b) : ∃ j m,
    Tree.EvalC (r15SearchFundedAgent .leaf (gpwN 4) r15SearchKTarget (d+1) 4)
      (garGS default b) r15SearchControllerExampleOutput j ∧
    Tree.EvalC (garGS default b)
      (r15SearchFundedAgent .leaf (gpwN 4) r15SearchKTarget (d+1) 4)
      r15SearchControllerExampleOutput m ∧ j≤b ∧ j<m ∧ m≤4000*j+2855 := by
  simpa only [r15SearchFundedK_spec,r15SearchControllerExampleOutput] using
    r15SearchFunded_family .leaf (gpwN 4) r15SearchKTarget default (d+1) 4 b (gpwVal_N 4) hb

/-- A sharper concrete payment from the exact runtime, on the very same code. -/
theorem r15SearchFundedK_exact (default : Tree) (b : Nat) (hb : 410562≤b) : ∃ m,
    Tree.EvalC (r15SearchFundedAgent .leaf (gpwN 4) r15SearchKTarget 1 4)
      (garGS default b) r15SearchControllerExampleOutput 410562 ∧
    Tree.EvalC (garGS default b)
      (r15SearchFundedAgent .leaf (gpwN 4) r15SearchKTarget 1 4)
      r15SearchControllerExampleOutput m ∧ 410562<m ∧ m≤4000*410562+2855 := by
  have ha := r15SearchFundedAgent_run (Y := garGS default b) r15SearchController_exact_example
  obtain ⟨m,hm,hl,hu⟩ := garGS_copy ha hb
  exact ⟨m,ha,hm,hl,hu⟩

/-- Insufficient payment invokes the actual simulator's default branch. -/
theorem r15SearchFundedK_insufficient (default : Tree) (b : Nat) (hb : b<410562) :
    Tree.Eval (garGS default b)
      (r15SearchFundedAgent .leaf (gpwN 4) r15SearchKTarget 1 4) default := by
  have ha := r15SearchFundedAgent_run (Y := garGS default b) r15SearchController_exact_example
  obtain ⟨m,hm,_,_⟩ := garGS_default (d := default) (b := b) (by
    intro r j hj
    obtain ⟨_,he⟩ := Tree.EvalC.det hj ha
    omega)
  exact hm.eval

end Gat
end TreeCalculus
