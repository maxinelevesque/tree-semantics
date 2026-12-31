/-
# A first-order bound for the bounded evaluator

The checker invokes `gpwApF`, a first-order implementation of the fuelled
`Tree.ap`. This module bounds the number of first-order run nodes as a function
of the unary fuel alone. Inputs and intermediate values may be arbitrarily
large: the program inspects their outer constructors but does not traverse
those trees except through recursive evaluator calls. The recurrence allows
three recursive calls at each unit of fuel.

* **`gsuAp_cost`**: `gpwApF` runs within `gsuApCost (gpwFuel n)` first-order
  nodes on input `△ n (△ f x)`.
* **`gsuAp_tree_cost`**: every run of the compiled evaluator costs at most
  `437 * gsuApCost (gpwFuel n) + 18` tree steps.
* **`gsuAp_out_size`** bounds the size of any value the fuelled evaluator returns.

Not proved here. This is not yet a tree-step bound for the checker or search;
their other calls and intermediate trees are analyzed in the subsequent
`GatSearchUpper*` modules, culminating in `GatSearchUpperBound`.
-/
import TreeCalculus.GatProvLobXProg
import TreeCalculus.GatCostFO
import TreeCalculus.Parallel
import TreeCalculus.Further

namespace TreeCalculus
namespace Gat

def gsuApCost : Nat → Nat
  | 0 => 1000
  | n + 1 => 3 * gsuApCost n + 1000

syntax "gsu_step" : tactic
macro_rules
  | `(tactic| gsu_step) => `(tactic| first
    | exact Tree.gcRunLe.var rfl
    | exact Tree.gcRunLe.leaf
    | (apply Tree.gcRunLe.caseLeaf; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseStem; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseFork; exact Tree.gcRunLe.var rfl)
    | apply Tree.gcRunLe.stem
    | apply Tree.gcRunLe.fork
    | (apply gcCall; exact rfl; assumption))

theorem gsuAp_cost : ∀ (n f x : Tree),
    Tree.gcRunLe gpwProg [.fork n (.fork f x)] gpwApF
      (gtOpt id (Tree.ap (gpwFuel n) f x)) (gsuApCost (gpwFuel n))
  | .leaf, _, _ => by simp only [gpwFuel, gsuApCost]; gc_run
  | .fork _ _, _, _ => by simp only [gpwFuel, gsuApCost]; gc_run
  | .stem m, .leaf, x => by simp only [gpwFuel, gsuApCost]; gc_run
  | .stem m, .stem u, x => by simp only [gpwFuel, gsuApCost]; gc_run
  | .stem m, .fork .leaf y, x => by simp only [gpwFuel, gsuApCost]; gc_run
  | .stem m, .fork (.stem x0) y, x => by
    have h1 := gsuAp_cost m x0 x
    cases e1 : Tree.ap (gpwFuel m) x0 x with
    | none =>
      rw [e1] at h1
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = none := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      simp only [gpwFuel, gsuApCost]
      gc_run
    | some xz =>
      rw [e1] at h1
      have h2 := gsuAp_cost m y x
      cases e2 : Tree.ap (gpwFuel m) y x with
      | none =>
        rw [e2] at h2
        have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = none := by
          simp only [gpwFuel, Tree.ap, e1, e2]
        rw [g]
        simp only [gpwFuel, gsuApCost]
        exact Tree.gcRunLe.weaken (by
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact h1
          repeat gsu_step
          apply Tree.gcRunLe.caseLeaf
          apply gcCall
          · exact rfl
          · exact h2
          repeat gsu_step) (by omega)
      | some yz =>
        rw [e2] at h2
        have h3 := gsuAp_cost m xz yz
        have g : Tree.ap (gpwFuel (.stem m)) (.fork (.stem x0) y) x = Tree.ap (gpwFuel m) xz yz := by
          simp only [gpwFuel, Tree.ap, e1, e2]
        rw [g]
        simp only [gpwFuel, gsuApCost]
        exact Tree.gcRunLe.weaken (by
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact h1
          repeat gsu_step
          apply Tree.gcRunLe.caseStem
          apply gcCall
          · exact rfl
          · exact h2
          repeat gsu_step) (by omega)
  | .stem m, .fork (.fork w x1) y, .leaf => by
    simp only [gpwFuel, gsuApCost]; gc_run
  | .stem m, .fork (.fork w x1) y, .stem u => by
    have h := gsuAp_cost m x1 u
    have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.stem u) = Tree.ap (gpwFuel m) x1 u := by
      simp only [gpwFuel, Tree.ap]
    rw [g]
    simp only [gpwFuel, gsuApCost]
    gc_run
  | .stem m, .fork (.fork w x1) y, .fork u v => by
    have h1 := gsuAp_cost m y u
    cases e1 : Tree.ap (gpwFuel m) y u with
    | none =>
      rw [e1] at h1
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.fork u v) = none := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      simp only [gpwFuel, gsuApCost]
      gc_run
    | some yu =>
      rw [e1] at h1
      have h2 := gsuAp_cost m yu v
      have g : Tree.ap (gpwFuel (.stem m)) (.fork (.fork w x1) y) (.fork u v) = Tree.ap (gpwFuel m) yu v := by
        simp only [gpwFuel, Tree.ap, e1]
      rw [g]
      simp only [gpwFuel, gsuApCost]
      gc_run

/-- Every variable of the search program has index at most 30. -/
theorem gsuProg_vars : ∀ (f : Nat) (body : Tree.FO),
    gpwProg[f]? = some body → Tree.gcVarsLe 30 body = true := by
  intro f body h
  have hall : gpwProg.all (Tree.gcVarsLe 30) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

/-- Every counted run of the compiled evaluator has the stated tree-step bound. -/
theorem gsuAp_tree_cost {n f x r : Tree} {m : Nat}
    (h : Tree.EvalC (Tree.fxEntry gpwProg 7) (.fork n (.fork f x)) r m) :
    m ≤ 437 * gsuApCost (gpwFuel n) + 18 := by
  obtain ⟨k, w, hc, hk⟩ := (gsuAp_cost n f x).toRunC
  have hv : Tree.gcVarsLe 30 gpwApF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 7) (body := gpwApF) rfl hc
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  omega

theorem gsuFuel_size : ∀ t : Tree, gpwFuel t ≤ t.size
  | .leaf => by simp [gpwFuel, Tree.size]
  | .stem t => by
    have ih := gsuFuel_size t
    simp only [gpwFuel, Tree.size]
    omega
  | .fork a b => by simp [gpwFuel]

theorem gsuApCost_mono {a b : Nat} (h : a ≤ b) : gsuApCost a ≤ gsuApCost b := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    cases a with
    | zero => simp only [gsuApCost]; omega
    | succ a =>
      have hi := ih (a := a) (by omega)
      simp only [gsuApCost]
      omega

/-- The evaluator bound expressed directly in the fuel tree's size. -/
theorem gsuAp_tree_size {n f x r : Tree} {m : Nat}
    (h : Tree.EvalC (Tree.fxEntry gpwProg 7) (.fork n (.fork f x)) r m) :
    m ≤ 437 * gsuApCost n.size + 18 := by
  have h1 := gsuAp_tree_cost h
  have h2 := Nat.mul_le_mul_left 437 (gsuApCost_mono (gsuFuel_size n))
  omega

theorem gsuCopies_le {a b r : Tree} {w s k : Nat} (h : Tree.EvalP a b r w s k) : k ≤ w := by
  induction h with
  | s _ _ _ ih1 ih2 ih3 => omega
  | tstem _ ih => omega
  | tfork _ _ ih1 ih2 => omega
  | _ => omega

theorem gsuEval_size {a b r : Tree} {w : Nat} (h : Tree.EvalC a b r w) :
    r.size ≤ (a.size + b.size) * 2 ^ w := by
  obtain ⟨s, k, hp⟩ := h.evalP
  have hk := gsuCopies_le hp
  have hs := hp.evalS.size_le
  exact Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))

/-- A size bound for a value returned by the unary-fuel evaluator. -/
theorem gsuAp_out_size {n f x v : Tree} (h : Tree.ap (gpwFuel n) f x = some v) :
    v.size ≤ ((Tree.fxEntry gpwProg 7).size + (.fork n (.fork f x) : Tree).size) *
      2 ^ (437 * gsuApCost (gpwFuel n) + 18) := by
  obtain ⟨k, w, hc, _⟩ := (gsuAp_cost n f x).toRunC
  rw [h] at hc
  have he := gcEntry_sim (P := gpwProg) (f := 7) (body := gpwApF) rfl hc
  have ht := gsuAp_tree_cost he
  have hs := gsuEval_size he
  have hp := Nat.mul_le_mul_left ((Tree.fxEntry gpwProg 7).size + (.fork n (.fork f x) : Tree).size)
    (Nat.pow_le_pow_right (by omega : 0 < 2) ht)
  simp only [gtOpt, Tree.size, id] at hs hp ⊢
  omega

end Gat
end TreeCalculus
