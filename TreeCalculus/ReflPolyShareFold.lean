/-
# Repeated binary combination in the memo semantics

`rpsTree a j` unfolds a binary application tree: both recursive branches
are the same preceding program and their results are applied to each other.
**`rps_binary_memo`** starts from an actual `EvalMS` run, and proves that each
additional binary level costs one charged dispatch when the common result's
self-application was recorded. The hypotheses refer to an existing run and
memo entry, not a supplied asymptotic cost annotation. **`rps_binary_disp`**
and **`rps_cost_lower`** show the corresponding memo-off run costs at least
`2^j * base`; **`rps_binary_example`** instantiates both with a concrete
tree. The output programs depend on
`j`: their ordinary unshared tree representations may be exponential in `j`.
This is not a fixed program running on a normal input of size `j`.

The charge is `EvalMS`'s dispatch count, with memo hits and table operations
free. This abstract sharing model follows the repository's model of disp
[disp], not a bound on actual table costs or materializing tree output.
Dal Lago, Martini and Zorzi, *General ramified recurrence is sound for
polynomial time* (DICE 2010), use graph sharing in their soundness proof;
this restricted calculation does not formalize their system.

Not proved here. This result does not extend `rptCheck` with general binary
folds, bound their compiled execution, or charge for constructing `rpsTree`.
-/
import TreeCalculus.Optimal

namespace TreeCalculus
namespace Tree

/-- Unroll a binary application whose two branches are the same program. -/
def rpsTree (a : Tree) : Nat → Tree
  | 0 => a
  | j + 1 => fork (stem (rpsTree a j)) (rpsTree a j)

/-- A shared subcomputation is dispatched once per additional binary level. -/
theorem rps_binary_memo {a v : Tree} {k : Nat} {M : Memo}
    (ha : isKLit a = false) (hv : ∀ w, v ≠ fork leaf w)
    (h : EvalMS .app [] a leaf v k M) (hm : (v, v, v) ∈ M) :
    ∀ j, ∃ M', EvalMS .app [] (rpsTree a j) leaf v (k + j) M' ∧
      (v, v, v) ∈ M' := by
  intro j
  induction j with
  | zero => exact ⟨M, by simpa [rpsTree] using h, hm⟩
  | succ j ih =>
    obtain ⟨M', hr, hvv⟩ := ih
    have hk : isKLit (rpsTree a j) = false := by
      cases j with
      | zero => exact ha
      | succ j => rfl
    have hb := hr.repos (q := .branch) (fun e => nomatch e) (fun _ => hk)
    have m0 : ∀ x y, Miss (Memo.Has []) x y := fun _ _ _ e => by cases e
    have hs := EvalMS.s (p := .app) (m0 _ _) hb hv
      (EvalMS.hit (fun _ => hk) (hr.mem fun e => nomatch e))
      (EvalMS.hit (fun e => nomatch e) hvv)
    refine ⟨(fork (stem (rpsTree a j)) (rpsTree a j), leaf, v) :: M', ?_, List.mem_cons_of_mem _ hvv⟩
    simpa [rpsTree, Nat.add_assoc] using hs

/-- Memo-off dispatch count of the repeated binary evaluation. -/
def rpsCost (base combine : Nat) : Nat → Nat
  | 0 => base
  | j + 1 => rpsCost base combine j + rpsCost base combine j + combine + 1

/-- The same generated trees without a memo evaluate both branches. -/
theorem rps_binary_disp {a v : Tree} {base combine : Nat}
    (ha : isKLit a = false) (hv : ∀ w, v ≠ fork leaf w)
    (h : EvalDisp a leaf v base) (hc : EvalDisp v v v combine) :
    ∀ j, EvalDisp (rpsTree a j) leaf v (rpsCost base combine j) := by
  intro j
  induction j with
  | zero => simpa [rpsTree, rpsCost] using h
  | succ j ih =>
    have hk : isKLit (rpsTree a j) = false := by
      cases j with
      | zero => exact ha
      | succ j => rfl
    have he := EvalDisp.s ih hv ih hc
    simpa [rpsTree, rpsCost, kc, hk] using he

/-- In particular, the memo-off cost dominates the doubled base cost. -/
theorem rps_cost_lower (base combine j : Nat) :
    2 ^ j * base ≤ rpsCost base combine j := by
  induction j with
  | zero => simp [rpsCost]
  | succ j ih =>
    simp only [rpsCost, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm 2 base, ← Nat.mul_assoc, Nat.mul_comm (2 ^ j * base) 2, Nat.two_mul]
    omega

/-- A fully instantiated family: linear memo dispatches and an exponential
lower bound without the memo. Its depth indexes generated code. -/
theorem rps_binary_example (j : Nat) :
    (∃ M', EvalMS .app [] (rpsTree (memoTower 1) j) leaf memoIdem (3 + j) M') ∧
    EvalDisp (rpsTree (memoTower 1) j) leaf memoIdem (rpsCost 3 2 j) ∧
    2 ^ j * 3 ≤ rpsCost 3 2 j := by
  obtain ⟨M, hm, hvv⟩ := memoTower_memo 0
  have ha : isKLit (memoTower 1) = false := rfl
  have hv : ∀ w, memoIdem ≠ fork leaf w := fun _ e => by cases e
  have hd : EvalDisp (memoTower 1) leaf memoIdem 3 := by
    simpa using memoTower_disp 0
  obtain ⟨M', hr, _⟩ := rps_binary_memo ha hv hm hvv j
  exact ⟨⟨M', hr⟩, rps_binary_disp ha hv hd memoIdem_disp j, rps_cost_lower 3 2 j⟩

end Tree
end TreeCalculus
