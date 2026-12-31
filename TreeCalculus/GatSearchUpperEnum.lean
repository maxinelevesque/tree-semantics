/-
# Costs of the enumeration's list operations

The search's height-bounded list builder uses first-order list operations.
The counted bounds below measure their first-order run nodes and apply to
arbitrary lists of trees; the elements are treated as shared values by the
first-order semantics.

* **`gsuMap_cost`**, **`gsuApp_cost`**, **`gsuPair_cost`**: linear list costs.
* **`gsuPairs_cost`**: a recursive explicit bound for generating the Cartesian
  product as encoded pairs.
* **`gsuStep_cost`**: a bound for one enumeration-generation step.
* **`gsuZero_cost`**, **`gsuDec_cost`**: explicit counter operation bounds.
* **`gsuAll_cost`**, **`gsuAll_tree_cost`**: the entire list builder.

Not proved here. The full search additionally runs the checker on candidates.
These lemmas do not yet bound `gpwSearchT` or `gpwCT`.
-/
import TreeCalculus.GatSearchUpperEq
import TreeCalculus.GatSearchUpper

namespace TreeCalculus
namespace Gat

theorem gsuMap_cost : ∀ l : List Tree,
    Tree.gcRunLe gpwProg [Tree.encEnv l] gpwMapStemF (Tree.encEnv (l.map Tree.stem))
      (100 * (l.length + 1))
  | [] => by gc_run
  | _ :: r => by
    have ih := gsuMap_cost r
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    gc_run

theorem gsuApp_cost : ∀ l1 l2 : List Tree,
    Tree.gcRunLe gpwProg [.fork (Tree.encEnv l1) (Tree.encEnv l2)] gpwAppF
      (Tree.encEnv (l1 ++ l2)) (100 * (l1.length + 1))
  | [], _ => by gc_run
  | _ :: r, l2 => by
    have ih := gsuApp_cost r l2
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    gc_run

theorem gsuPair_cost (x : Tree) : ∀ l : List Tree,
    Tree.gcRunLe gpwProg [.fork x (Tree.encEnv l)] gpwPairAF
      (Tree.encEnv (l.map (fun b => Tree.fork x b))) (100 * (l.length + 1))
  | [] => by gc_run
  | _ :: r => by
    have ih := gsuPair_cost x r
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    gc_run

def gsuPairsCost (width : Nat) : Nat → Nat
  | 0 => 100
  | n + 1 => gsuPairsCost width n + 1000 + 200 * (width + 1)

theorem gsuPairs_cost (l : List Tree) : ∀ l1 : List Tree,
    Tree.gcRunLe gpwProg [.fork (Tree.encEnv l1) (Tree.encEnv l)] gpwPairsF
      (Tree.encEnv (l1.flatMap (fun a => l.map (fun b => Tree.fork a b))))
      (gsuPairsCost l.length l1.length)
  | [] => by simp only [List.flatMap_nil, List.length_nil, gsuPairsCost]; gc_run
  | a :: r => by
    have ih := gsuPairs_cost l r
    have ia := gsuPair_cost a l
    have iapp := gsuApp_cost (l.map (fun b => Tree.fork a b))
      (r.flatMap (fun a => l.map (fun b => Tree.fork a b)))
    simp only [List.length_map] at iapp
    simp only [List.flatMap_cons, List.length_cons, gsuPairsCost]
    gc_run

/-- Cost of one generation of the height-bounded list. -/
def gsuStepCost (n : Nat) : Nat := gsuPairsCost n n + 300 * (n + 1) + 1000

theorem gsuStep_cost (l : List Tree) :
    Tree.gcRunLe gpwProg [Tree.encEnv l] gpwStepF
      (Tree.encEnv (.leaf :: (l.map Tree.stem ++
        l.flatMap (fun a => l.map (fun b => Tree.fork a b)))))
      (gsuStepCost l.length) := by
  have i1 := gsuMap_cost l
  have i2 := gsuPairs_cost l l
  have i3 := gsuApp_cost (l.map Tree.stem)
    (l.flatMap (fun a => l.map (fun b => Tree.fork a b)))
  simp only [List.length_map] at i3
  simp only [gsuStepCost]
  gc_run

theorem gsuZero_cost : ∀ t : Tree,
    Tree.gcRunLe gpwProg [t] gpwZeroF (gtBool (gpwZeroB t)) (100 * (Tree.gcSz t + 1))
  | .leaf => by gc_run
  | .stem _ => by gc_run
  | .fork a u => by
    have ih := gsuZero_cost u
    simp only [Tree.gcSz, Nat.mul_add, Nat.mul_one]
    gc_run

def gsuDecCost : Tree → Nat
  | .leaf => 100
  | .stem _ => 100
  | .fork _ u => gsuDecCost u + 100 * (Tree.gcSz u + 1) + 1000

theorem gsuDec_cost : ∀ t : Tree,
    Tree.gcRunLe gpwProg [t] gpwDecF (gpwDec t) (gsuDecCost t)
  | .leaf => by simp only [gsuDecCost]; gc_run
  | .stem u => by simp only [gsuDecCost]; gc_run
  | .fork a u => by
    have iz := gsuZero_cost u
    have ih := gsuDec_cost u
    cases hz : gpwZeroB u
    · rw [hz] at iz
      simp only [gpwDec, hz, gsuDecCost]
      gc_run
    · rw [hz] at iz
      simp only [gpwDec, hz, gsuDecCost]
      gc_run

/-- Bound for building all candidates, following the actual decremented counter. -/
def gsuAllCost : Nat → Tree → Nat
  | 0, kN => 100 * (Tree.gcSz kN + 1) + 1000
  | n + 1, kN => gsuAllCost n (gpwDec kN) + 100 * (Tree.gcSz kN + 1) +
      gsuDecCost kN + gsuStepCost (gsuCount n) + 1000

theorem gsuAll_cost : ∀ (n : Nat) (kN : Tree), gpwVal kN = n →
    Tree.gcRunLe gpwProg [kN] gpwAllF (Tree.encEnv (gpwAll n)) (gsuAllCost n kN)
  | 0, kN, h => by
    have iz := gsuZero_cost kN
    have hz : gpwZeroB kN = true := by rw [gpwZeroB_eq]; exact decide_eq_true h
    rw [hz] at iz
    simp only [gsuAllCost]
    gc_run
  | n + 1, kN, h => by
    have iz := gsuZero_cost kN
    have hz : gpwZeroB kN = false := by rw [gpwZeroB_eq]; exact decide_eq_false (by omega)
    rw [hz] at iz
    have idec := gsuDec_cost kN
    have ih := gsuAll_cost n (gpwDec kN) (by rw [gpwDec_val]; omega)
    have istep := gsuStep_cost (gpwAll n)
    rw [gsuAll_length] at istep
    simp only [gpwAll, gsuAllCost]
    gc_run

theorem gsuAll_tree_cost {kN r : Tree} {m : Nat}
    (h : Tree.EvalC (Tree.fxEntry gpwProg 18) kN r m) :
    m ≤ 437 * gsuAllCost (gpwVal kN) kN + 18 := by
  obtain ⟨k, w, hc, hk⟩ := (gsuAll_cost (gpwVal kN) kN rfl).toRunC
  have hv : Tree.gcVarsLe 30 gpwAllF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 18) (body := gpwAllF) rfl hc
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  omega

end Gat
end TreeCalculus
