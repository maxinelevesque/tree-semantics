/-
# The proof checker's equality cost

The search program uses its own program table even for the shared tree-equality
body. Its equality loop has a first-order node bound linear in the size of the
second tree. The exact compiler simulation yields a tree-step bound.

* **`gsuEq_cost`**: equality takes at most `40 * Tree.gcSz b` first-order nodes.
* **`gsuEq_tree_cost`**: its compiled entry takes at most
  `437 * (40 * Tree.gcSz b) + 18` tree steps on `△ a b`.

Not proved here. The full proof checker also uses bounded evaluation,
arithmetic and recursive proof traversal; this module does not bound those or
proof search.
-/
import TreeCalculus.GatSearchUpperAp

namespace TreeCalculus
namespace Gat

theorem gsuEq_cost : ∀ a b : Tree,
    Tree.gcRunLe gpwProg [.fork a b] gtEqF (gtBool (decide (a = b))) (40 * Tree.gcSz b)
  | .leaf, .leaf => by gc_run
  | .leaf, .stem _ => by gc_run
  | .leaf, .fork _ _ => by gc_run
  | .stem _, .leaf => by gc_run
  | .stem a, .stem b => by
    have ih := gsuEq_cost a b
    simp only [Tree.stem.injEq]
    gc_run
  | .stem _, .fork _ _ => by gc_run
  | .fork _ _, .leaf => by gc_run
  | .fork _ _, .stem _ => by gc_run
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gsuEq_cost a1 b1
    have ih2 := gsuEq_cost a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    gc_run

theorem gsuEq_tree_cost {a b r : Tree} {m : Nat}
    (h : Tree.EvalC (Tree.fxEntry gpwProg 0) (.fork a b) r m) :
    m ≤ 437 * (40 * Tree.gcSz b) + 18 := by
  obtain ⟨k, w, hc, hk⟩ := (gsuEq_cost a b).toRunC
  have hv : Tree.gcVarsLe 30 gtEqF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 0) (body := gtEqF) rfl hc
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  omega

end Gat
end TreeCalculus
