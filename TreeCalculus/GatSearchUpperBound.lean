/-
# Explicit costs of checker and proof search

The bound is an executable total expression built from structural recurrences.
It deliberately follows actual intermediate checker values and takes a
maximum over the finite candidate list; evaluating this expression can be very
expensive, and it is not a size-only asymptotic formula. It bounds the
existing compiled search, not a replacement enumeration.

* **`gsuAcc_cost`** bounds one acceptance test in first-order nodes.
* **`gsuCT_cost`** bounds every tree-step run of the compiled checker `gpwCT`.
* **`gsuSearch_cost`** bounds every tree-step run of `gpwSearchT` by the
  explicit total expression `gsuSearchBound Ax kN s`.

Not proved here. The later `GatSearchClosed*` modules give target-independent
arithmetic size bounds, a directly generated exact-size replacement and
explicit funded bot regions. An elementary simplification, tight runtime
comparison and exact arena crossover remain open.
-/
import TreeCalculus.GatSearchUpperChk

namespace TreeCalculus
namespace Gat

def gsuAccExtra (kN s result : Tree) : Nat :=
  match result with
  | .stem (.fork _ c) => 40 * Tree.gcSz s + gsuLLCost c kN
  | _ => 0

def gsuAccCost (Ax kN t s : Tree) : Nat :=
  gsuChkCost Ax .leaf t + gsuAccExtra kN s (gpwChkT Ax .leaf t) + 10000

theorem gsuAcc_cost (Ax kN t s : Tree) :
    Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) (gsuAccCost Ax kN t s) := by
  have ic := gsuChk_cost Ax .leaf t
  rcases gpwChkT_shape Ax .leaf t with h | ⟨s1, c, h⟩
  · rw [h] at ic
    simp only [gpwAccB, h, gsuAccCost, gsuAccExtra]
    gc_run
  · rw [h] at ic
    have ie := gsuEq_cost s1 s
    have il := (gsuLL_cost c kN).1
    by_cases hs : s1 = s
    · rw [decide_eq_true hs] at ie
      simp only [gpwAccB, h, decide_eq_true hs, Bool.true_and, gsuAccCost, gsuAccExtra]
      gc_run
    · rw [decide_eq_false hs] at ie
      simp only [gpwAccB, h, decide_eq_false hs, Bool.false_and, gsuAccCost, gsuAccExtra]
      gc_run

theorem gsuCT_cost {Ax kN t s r : Tree} {m : Nat}
    (h : Tree.EvalC gpwCT (.fork Ax (.fork kN (.fork t s))) r m) :
    m ≤ 437 * gsuAccCost Ax kN t s + 18 := by
  obtain ⟨k, w, hc, hk⟩ := (gsuAcc_cost Ax kN t s).toRunC
  have hv : Tree.gcVarsLe 30 gpwAccF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 11) (body := gpwAccF) rfl hc
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  omega

def gsuMaxCost (Ax kN s : Tree) (ts : List Tree) : Nat :=
  (ts.map (fun t => gsuAccCost Ax kN t s)).foldr max 0

theorem gsuMaxCost_mem (Ax kN s : Tree) : ∀ (ts : List Tree) (t : Tree), t ∈ ts →
    gsuAccCost Ax kN t s ≤ gsuMaxCost Ax kN s ts
  | [], _, h => by simp at h
  | a :: ts, t, h => by
    simp only [List.mem_cons] at h
    simp only [gsuMaxCost, List.map_cons, List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (gsuMaxCost_mem Ax kN s ts t h) (Nat.le_max_right _ _)

def gsuSearchBound (Ax kN s : Tree) : Nat :=
  437 * (gsuAllCost (gpwVal kN) kN +
    gsuAnyCost (gsuMaxCost Ax kN s (gpwAll (gpwVal kN))) (gsuCount (gpwVal kN)) + 1000) + 18

theorem gsuSearch_cost {Ax kN s r : Tree} {m : Nat}
    (h : Tree.EvalC gpwSearchT (.fork Ax (.fork kN s)) r m) :
    m ≤ gsuSearchBound Ax kN s := by
  apply gsuSearch_tree_cost_of_check (c := gsuMaxCost Ax kN s (gpwAll (gpwVal kN))) _ h
  intro t ht
  exact Tree.gcRunLe.weaken (gsuAcc_cost Ax kN t s) (gsuMaxCost_mem Ax kN s _ _ ht)

end Gat
end TreeCalculus
