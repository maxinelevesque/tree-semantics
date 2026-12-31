/-
# Arithmetic costs used by the proof checker

The compiled checker represents sizes as binary trees. The bounds here follow
the actual first-order increment, addition and size programs, including the
intermediate numeral supplied to increment. All cost functions terminate by
structural recursion on their explicit inputs.

* **`gsuInc_cost`**, **`gsuAdd_cost`**, **`gsuSizeB_cost`**, **`gsuLL_cost`**
  bound the first-order nodes of increment, addition, size and comparison.
* **`gsuNth_cost`**, **`gsuChain_cost`** bound lookup and chain construction.

Not proved here. These intermediate-value-dependent recurrences have not been
replaced by bounds in the input sizes. Composition into structural checker and
search running-time bounds is supplied in `GatSearchUpperBound`.
-/
import TreeCalculus.GatSearchUpperLoop

namespace TreeCalculus
namespace Gat

theorem gsuInc_cost : ∀ t : Tree,
    Tree.gcRunLe gpwProg [t] gpwIncF (gpwInc t) (100 * (Tree.gcSz t + 1))
  | .leaf => by gc_run
  | .stem u => by
    have ih := gsuInc_cost u
    simp only [Tree.gcSz, Nat.mul_add, Nat.mul_one]
    gc_run
  | .fork _ _ => by gc_run

def gsuAddCost : Tree → Tree → Nat
  | .leaf, _ => 1000
  | .stem _, .leaf => 1000
  | .stem x, .stem y => gsuAddCost x y + 100 * (Tree.gcSz (gpwAdd x y) + 1) + 1000
  | .stem x, .fork _ y => gsuAddCost x y + 1000
  | .fork _ _, .leaf => 1000
  | .fork _ x, .stem y => gsuAddCost x y + 1000
  | .fork _ x, .fork _ y => gsuAddCost x y + 1000

theorem gsuAdd_cost : ∀ x y : Tree,
    Tree.gcRunLe gpwProg [.fork x y] gpwAddF (gpwAdd x y) (gsuAddCost x y)
  | .leaf, _ => by simp only [gsuAddCost]; gc_run
  | .stem _, .leaf => by simp only [gsuAddCost]; gc_run
  | .stem x, .stem y => by
    have ih := gsuAdd_cost x y
    have hi := gsuInc_cost (gpwAdd x y)
    simp only [gsuAddCost]
    gc_run
  | .stem x, .fork _ y => by
    have ih := gsuAdd_cost x y
    simp only [gsuAddCost]
    gc_run
  | .fork _ _, .leaf => by simp only [gsuAddCost]; gc_run
  | .fork _ x, .stem y => by
    have ih := gsuAdd_cost x y
    simp only [gsuAddCost]
    gc_run
  | .fork _ x, .fork _ y => by
    have ih := gsuAdd_cost x y
    simp only [gsuAddCost]
    gc_run

def gsuSizeBCost : Tree → Nat
  | .leaf => 1000
  | .stem u => gsuSizeBCost u + 100 * (Tree.gcSz (gpwSizeB u) + 1) + 1000
  | .fork a b => gsuSizeBCost a + gsuSizeBCost b + gsuAddCost (gpwSizeB a) (gpwSizeB b) +
      100 * (Tree.gcSz (gpwAdd (gpwSizeB a) (gpwSizeB b)) + 1) + 1000

theorem gsuSizeB_cost : ∀ t : Tree,
    Tree.gcRunLe gpwProg [t] gpwSizeF (gpwSizeB t) (gsuSizeBCost t)
  | .leaf => by simp only [gsuSizeBCost]; gc_run
  | .stem u => by
    have i1 := gsuSizeB_cost u
    have i2 := gsuInc_cost (gpwSizeB u)
    simp only [gsuSizeBCost]
    gc_run
  | .fork a b => by
    have ia := gsuSizeB_cost a
    have ib := gsuSizeB_cost b
    have i3 := gsuAdd_cost (gpwSizeB a) (gpwSizeB b)
    have i4 := gsuInc_cost (gpwAdd (gpwSizeB a) (gpwSizeB b))
    simp only [gsuSizeBCost]
    gc_run

def gsuLLCost : Tree → Tree → Nat
  | .leaf, .leaf => 1000
  | .leaf, .stem _ => 1000
  | .leaf, .fork _ y => 100 * (Tree.gcSz y + 1) + 1000
  | .stem _, .leaf => 1000
  | .stem x, .stem y => gsuLLCost x y + 1000
  | .stem x, .fork _ y => gsuLLCost x y + 1000
  | .fork _ x, .leaf => 100 * (Tree.gcSz x + 1) + 1000
  | .fork _ x, .stem y => gsuLLCost x y + 1000
  | .fork _ x, .fork _ y => gsuLLCost x y + 1000

theorem gsuLL_cost : ∀ x y : Tree,
    Tree.gcRunLe gpwProg [.fork x y] gpwLeF (gtBool (gpwLL x y).1) (gsuLLCost x y) ∧
    Tree.gcRunLe gpwProg [.fork x y] gpwLtF (gtBool (gpwLL x y).2) (gsuLLCost x y)
  | .leaf, .leaf => ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .leaf, .stem _ => ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .leaf, .fork a y => by
    have iz := gsuZero_cost y
    refine ⟨by simp only [gsuLLCost]; gc_run, ?_⟩
    cases hz : gpwZeroB y
    · rw [hz] at iz
      simp only [gsuLLCost, gpwLL, hz, Bool.not_false]
      gc_run
    · rw [hz] at iz
      simp only [gsuLLCost, gpwLL, hz, Bool.not_true]
      gc_run
  | .stem _, .leaf => ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .stem x, .stem y => by
    obtain ⟨i1, i2⟩ := gsuLL_cost x y
    exact ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .stem x, .fork _ y => by
    obtain ⟨i1, i2⟩ := gsuLL_cost x y
    exact ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .fork _ x, .leaf => by
    have iz := gsuZero_cost x
    exact ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .fork _ x, .stem y => by
    obtain ⟨i1, i2⟩ := gsuLL_cost x y
    exact ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩
  | .fork _ x, .fork _ y => by
    obtain ⟨i1, i2⟩ := gsuLL_cost x y
    exact ⟨by simp only [gsuLLCost]; gc_run, by simp only [gsuLLCost]; gc_run⟩

theorem gsuNth_cost : ∀ (ctx i : Tree),
    Tree.gcRunLe gpwProg [.fork ctx i] gpwNthF (gtOpt id (gpwNth ctx (gpwFuel i)))
      (1000 * (Tree.gcSz ctx + 1))
  | .leaf, _ => by gc_run
  | .stem _, _ => by gc_run
  | .fork _ _, .leaf => by gc_run
  | .fork a r, .stem i => by
    have ih := gsuNth_cost r i
    simp only [Tree.gcSz, Nat.mul_add, Nat.mul_one]
    gc_run
  | .fork _ _, .fork _ _ => by gc_run

theorem gsuChain_cost : ∀ (hs c : Tree),
    Tree.gcRunLe gpwProg [.fork hs c] gpwChainF (gpwChain hs c)
      (1000 * (Tree.gcSz hs + 1))
  | .leaf, _ => by gc_run
  | .stem _, _ => by gc_run
  | .fork e r, c => by
    have ih := gsuChain_cost r c
    simp only [Tree.gcSz, Nat.mul_add, Nat.mul_one]
    cases e <;> gc_run

end Gat
end TreeCalculus
