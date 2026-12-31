/-
# A guard for priced reflection: a tree that certifies a witness as large as a grade

The priced reflection rule of `GatBoundConSys` reflects a box `□ₖ φ` only on
an axiom input that carries a *witness* `w` with `|w| ≥ k`, so that the
axiom instance, whose proof contains `w`, costs more than `k`. The check that
the witness is large enough is a hypothesis of the axiom, an evaluation claim
about one fixed tree, the guard `gbkGT`. This module builds the guard and
proves the two facts the rule needs.

**The guard.** `gbkG kN w` reads the grade `kN` as a binary numeral (bits as
in `gpwVal`: `△` ends, a stem is a one, a fork a zero) and asks `w` to contain
a complete binary tree with one level per bit: `gbkG △ w = true`, and on a
bit followed by `r`, `w` must be a fork `△ w₁ w₂` with `gbkG r w₁` and
`gbkG r w₂`. It is a one-function first-order program `gbkGP`, compiled by
`GatRun`'s compiler into the closed tree `gbkGT = fxEntry gbkGP 0`.

**Soundness of the guard** (`gbkG_le`, `gbkGT_tt`): if `gbkGT (△ kN w)` evaluates
to `tt` then `gpwVal kN ≤ |w|`. (A bit followed by `r` has value at most
`2 val r + 1`, and the two halves each have size at least `val r`.)

**Completeness with a cost** (`gbkWit`, `gbkGT_runC`, `gbkWit_N`): the witness
`gbkWit kN` (the complete tree with one level per bit) passes, the tree
`gbkGT` accepts it in at most `2100 |gbkWit kN| + 18` steps (an exact
simulation of the compiled program, `GatCostSim.gcEntry_sim`, with the weights
of each node counted), and for the numeral of `k`, `|gbkWit ⌜k⌝| ≤ 4k + 1`.
So the guard for grade `k` is proved by running in at most `8400 k + 2118`
steps (`gbkGuard_run`): linear in `k`.

* `gbkGF`, `gbkGP`, `gbkGP_wf`, `gbkGT`                 the program and the tree
* `gbkG`, `gbkG_run`, **`gbkG_le`**, `gbkGT_eval`, **`gbkGT_tt`**   what it computes; soundness
* `gbkWit`, `gbkG_wit`, `gbkG_runC`, **`gbkGT_runC`**    the witness and its run, with a cost
* `gbkWit_Nf`, **`gbkWit_N`**, **`gbkGuard_run`**        `|gbkWit ⌜k⌝| ≤ 4k + 1`; the run for `⌜k⌝`

Not proved here. The constant 2100 per node is an upper bound from the
compiler's weights, not an exact count. The size of the tree `gbkGT` itself
is not computed (it enters later costs as the constant `gbkGT.size`).
Nothing is claimed about the guard on inputs other than its witnesses
beyond soundness.
-/
import TreeCalculus.GatCostSim
import TreeCalculus.GatProvLobXSys

namespace TreeCalculus
namespace Gat

/-! ## The program -/

/-- The recursive branch, with the witness at variable `i` and the rest of
the grade at the variable just below it: `w` must be `△ w₁ w₂`, then
`G (△ r w₁)` and, if that is `tt`, `G (△ r w₂)`. -/
def gbkGBr (i : Nat) : Tree.FO :=
  .case (.var i) .leaf .leaf
    (.case (.call 0 (.fork (.var 2) (.var 1))) .leaf (.call 0 (.fork (.var 3) (.var 1))) .leaf)

/-- **The guard's body**, on `△ kN w`. -/
def gbkGF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.stem .leaf) (gbkGBr 1) (gbkGBr 2))

/-- The guard as a one-function program. -/
def gbkGP : List Tree.FO := [gbkGF]

theorem gbkGP_wf : Tree.WFP gbkGP := by
  intro f body h
  have hall : gbkGP.all (fun b => gtWfeB gbkGP.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-- **The guard tree.** -/
def gbkGT : Tree := Tree.fxEntry gbkGP 0

/-- What the guard computes. -/
def gbkG : Tree → Tree → Bool
  | .leaf, _ => true
  | .stem _, .leaf => false
  | .stem _, .stem _ => false
  | .stem r, .fork w1 w2 => gbkG r w1 && gbkG r w2
  | .fork _ _, .leaf => false
  | .fork _ _, .stem _ => false
  | .fork _ r, .fork w1 w2 => gbkG r w1 && gbkG r w2

theorem gbkG_run : ∀ kN w : Tree, Tree.Run gbkGP [.fork kN w] gbkGF (gtBool (gbkG kN w))
  | .leaf, w =>
    Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.stem Tree.Run.leaf))
  | .stem r, .leaf =>
    Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
      (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf))
  | .stem r, .stem u =>
    Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
      (Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf))
  | .stem r, .fork w1 w2 => by
    have ih1 := gbkG_run r w1
    have ih2 := gbkG_run r w2
    show Tree.Run gbkGP _ gbkGF (gtBool (gbkG r w1 && gbkG r w2))
    cases h1 : gbkG r w1
    · rw [h1] at ih1
      exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
        (Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih1)
          Tree.Run.leaf)))
    · rw [h1] at ih1
      exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem (Tree.Run.var rfl)
        (Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih1)
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih2))))
  | .fork z r, .leaf =>
    Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf))
  | .fork z r, .stem u =>
    Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseFork (Tree.Run.var rfl)
      (Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf))
  | .fork z r, .fork w1 w2 => by
    have ih1 := gbkG_run r w1
    have ih2 := gbkG_run r w2
    show Tree.Run gbkGP _ gbkGF (gtBool (gbkG r w1 && gbkG r w2))
    cases h1 : gbkG r w1
    · rw [h1] at ih1
      exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseFork (Tree.Run.var rfl)
        (Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih1)
          Tree.Run.leaf)))
    · rw [h1] at ih1
      exact Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseFork (Tree.Run.var rfl)
        (Tree.Run.caseFork (Tree.Run.var rfl) (Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih1)
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih2))))

/-- **Soundness of the guard**: a passing witness is at least as large as
the value of the grade. -/
theorem gbkG_le : ∀ kN w : Tree, gbkG kN w = true → gpwVal kN ≤ w.size
  | .leaf, w, _ => Nat.zero_le w.size
  | .stem _, .leaf, h => by simp [gbkG] at h
  | .stem _, .stem _, h => by simp [gbkG] at h
  | .stem r, .fork w1 w2, h => by
    simp only [gbkG, Bool.and_eq_true] at h
    have h1 := gbkG_le r w1 h.1
    have h2 := gbkG_le r w2 h.2
    simp only [gpwVal, Tree.size]
    omega
  | .fork _ _, .leaf, h => by simp [gbkG] at h
  | .fork _ _, .stem _, h => by simp [gbkG] at h
  | .fork _ r, .fork w1 w2, h => by
    simp only [gbkG, Bool.and_eq_true] at h
    have h1 := gbkG_le r w1 h.1
    have h2 := gbkG_le r w2 h.2
    simp only [gpwVal, Tree.size]
    omega

theorem gbkGT_eval (kN w : Tree) : Tree.Eval gbkGT (.fork kN w) (gtBool (gbkG kN w)) :=
  ((Tree.fxCompile_exact gbkGP gbkGP_wf (f := 0) (body := gbkGF) rfl).2 _ _).1 (gbkG_run kN w)

/-- **If the guard tree answers `tt` on `△ kN w`, then `val kN ≤ |w|`.** -/
theorem gbkGT_tt {kN w : Tree} (h : Tree.Eval gbkGT (.fork kN w) Tree.tt) : gpwVal kN ≤ w.size := by
  have e := Tree.Eval.det h (gbkGT_eval kN w)
  cases hb : gbkG kN w
  · rw [hb] at e
    simp [gtBool, Tree.tt] at e
  · exact gbkG_le kN w hb

/-! ## The witness and its run, with a cost -/

/-- **The witness for a grade**: the complete binary tree with one level per bit. -/
def gbkWit : Tree → Tree
  | .leaf => .leaf
  | .stem r => .fork (gbkWit r) (gbkWit r)
  | .fork _ r => .fork (gbkWit r) (gbkWit r)

theorem gbkG_wit : ∀ kN : Tree, gbkG kN (gbkWit kN) = true
  | .leaf => rfl
  | .stem r => by simp only [gbkWit, gbkG, gbkG_wit r, Bool.and_self]
  | .fork _ r => by simp only [gbkWit, gbkG, gbkG_wit r, Bool.and_self]

/-- The weighted run of the program on a witness: at most 2100 per node. -/
theorem gbkG_runC : ∀ kN : Tree, ∃ k n,
    Tree.gcRunC gbkGP [.fork kN (gbkWit kN)] gbkGF Tree.tt k n ∧ n ≤ 2100 * (gbkWit kN).size
  | .leaf => ⟨_, _, Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseLeaf (Tree.gcRunC.var rfl) (Tree.gcRunC.stem Tree.gcRunC.leaf)),
      by simp only [gbkWit, Tree.size]; omega⟩
  | .stem r => by
    obtain ⟨k1, n1, h1, b1⟩ := gbkG_runC r
    exact ⟨_, _, Tree.gcRunC.caseFork (Tree.gcRunC.var rfl) (Tree.gcRunC.caseStem (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl) (Tree.gcRunC.caseStem
        (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl h1)
        (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl h1)))),
      by simp only [gbkWit, Tree.size]; omega⟩
  | .fork z r => by
    obtain ⟨k1, n1, h1, b1⟩ := gbkG_runC r
    exact ⟨_, _, Tree.gcRunC.caseFork (Tree.gcRunC.var rfl) (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl) (Tree.gcRunC.caseStem
        (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl h1)
        (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl h1)))),
      by simp only [gbkWit, Tree.size]; omega⟩

/-- **The guard tree accepts the witness**, within `2100 |w| + 18` steps. -/
theorem gbkGT_runC (kN : Tree) : ∃ n, n ≤ 2100 * (gbkWit kN).size + 18 ∧
    Tree.EvalC gbkGT (.fork kN (gbkWit kN)) Tree.tt n := by
  obtain ⟨k, n, h, hb⟩ := gbkG_runC kN
  exact ⟨n + 18, by omega, gcEntry_sim (P := gbkGP) (f := 0) rfl h⟩

/-- The witness of a binary numeral is linear in its value. -/
theorem gbkWit_Nf : ∀ f n : Nat, n ≤ f →
    (gbkWit (gpwNf f n)).size ≤ 4 * n + 1 ∧ (n ≠ 0 → (gbkWit (gpwNf f n)).size + 1 ≤ 4 * n)
  | 0, n, h => by
    have e : n = 0 := by omega
    subst e
    simp [gpwNf, gbkWit, Tree.size]
  | f + 1, n, h => by
    by_cases h0 : n = 0
    · subst h0
      simp [gpwNf, gbkWit, Tree.size]
    · have ih := gbkWit_Nf f (n / 2) (by omega)
      have key : (gbkWit (gpwNf (f + 1) n)).size = 2 * (gbkWit (gpwNf f (n / 2))).size + 1 := by
        by_cases h1 : n % 2 = 1
        · rw [gpwNf, gpwIfF h0, gpwIfT h1]
          simp only [gbkWit, Tree.size] <;> omega
        · rw [gpwNf, gpwIfF h0, gpwIfF h1]
          simp only [gbkWit, Tree.size] <;> omega
      rw [key]
      by_cases hm : n / 2 = 0
      · have := ih.1
        exact ⟨by omega, fun _ => by omega⟩
      · have := ih.2 hm
        exact ⟨by omega, fun _ => by omega⟩

/-- **`|gbkWit ⌜k⌝| ≤ 4k + 1`.** -/
theorem gbkWit_N (k : Nat) : (gbkWit (gpwN k)).size ≤ 4 * k + 1 :=
  (gbkWit_Nf k k (Nat.le_refl k)).1

/-- **The guard for the numeral of `k` holds by a run of at most `8400 k + 2118` steps.** -/
theorem gbkGuard_run (k : Nat) : ∃ n, n ≤ 8400 * k + 2118 ∧
    Tree.EvalC gbkGT (.fork (gpwN k) (gbkWit (gpwN k))) Tree.tt n := by
  obtain ⟨n, hn, h⟩ := gbkGT_runC (gpwN k)
  have := gbkWit_N k
  exact ⟨n, by omega, h⟩

end Gat
end TreeCalculus
