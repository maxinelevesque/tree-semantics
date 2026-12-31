/-
# Accepting histories as certificates: how big they are

`GatRev` shows that the history of an accepting run of the reversible checker
determines the derivation (`gvCert_inj`), so accepting histories are certificates of
derivability that are checked by running a tree backwards (`gvCert_sound`). Here they
are measured against the derivation, in number of records, and the reversible run's
cost is bounded by the derivation, using the bounds on the checker's tree calculus cost
of `GatCost` (below, by height) and `GatCostFO` (above, by the sizes of the goals).

**Records against steps.** A tree calculus run of `k` steps has a history of between
`k` and `3k` records (`gvHist_length`): one per rule, and S adds two returns and triage
on a fork one.

**Against the derivation.** An accepting history of `d` has at least
`(gcHeight d + 2) / 2` records, by `gcCheck_height`, and at most
`3 (437 (gcChkB P J d + 100) + 18)`, by `gcCheckT_upper`, where `gcChkB` adds up, over
the nodes of `d`, 500 plus 40 times the sizes of the node's goal, of the largest
declaration and of the data recorded at the node (`gvCert_records`). The reversible run's cost
obeys the same kind of bounds, with the factors 1915 and 7668 of `GatRevCost`
(`gvCheck_cost_deriv`).

* **`gvHist_length`**             `EvalC a b r k → ∃ hs, RhEval a b r hs ∧ k ≤ |hs| ≤ 3k`
* **`gvCert_records`**            an accepting history `rhHist hs` of `d` has
                                  `gcHeight d + 2 ≤ 2 |hs|` and
                                  `|hs| ≤ 3 (437 (gcChkB P J d + 100) + 18)`
* **`gvCheck_cost_deriv`**        the cost `c` of an accepting reversible run satisfies
                                  `1915 (gcHeight d + 2) + 5802 ≤ 2c` and
                                  `c ≤ 7668 (437 (gcChkB P J d + 100) + 18) + 2901`

**Not proved here.** These count records, not the size of the history as a tree: the
records of K and triage keep erased subtrees, which are pieces of the checker tree
and of the code, and their total size is not bounded here, and as trees it can be large. So "certificate" means a tree from which the derivation is
recovered by a backward run, not a short proof. The upper bound is through `gcChkB`,
which can exceed the size of the derivation (goals are counted at every node).

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.GatRevCost
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace RevTC
open Tree

/-- **A run of `k` steps has between `k` and `3k` records.** -/
theorem gvHist_length {a b r : Tree} {k : Nat} (h : EvalC a b r k) :
    ∃ hs, RhEval a b r hs ∧ k ≤ hs.length ∧ hs.length ≤ 3 * k := by
  induction h with
  | leaf z => exact ⟨_, .leaf z, by simp, by simp⟩
  | stem u z => exact ⟨_, .stem u z, by simp, by simp⟩
  | k y z => exact ⟨_, .k y z, by simp, by simp⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨h₁, e₁, l₁, u₁⟩ := ih₁
    obtain ⟨h₂, e₂, l₂, u₂⟩ := ih₂
    obtain ⟨h₃, e₃, l₃, u₃⟩ := ih₃
    refine ⟨_, .s e₁ e₂ e₃, ?_, ?_⟩ <;> simp only [List.length_append, List.length_cons,
      List.length_nil] <;> omega
  | tleaf a b c => exact ⟨_, .tleaf a b c, by simp, by simp⟩
  | tstem _ ih =>
    obtain ⟨h₁, e₁, l₁, u₁⟩ := ih
    refine ⟨_, .tstem e₁, ?_, ?_⟩ <;> simp only [List.length_append, List.length_cons,
      List.length_nil] <;> omega
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨h₁, e₁, l₁, u₁⟩ := ih₁
    obtain ⟨h₂, e₂, l₂, u₂⟩ := ih₂
    refine ⟨_, .tfork e₁ e₂, ?_, ?_⟩ <;> simp only [List.length_append, List.length_cons,
      List.length_nil] <;> omega

end RevTC

namespace Gat
open RevTC
open Examples

/-- **The size of an accepting history, in records, against the derivation.** -/
theorem gvCert_records {P : Pres} {J : Judgement} {d : Deriv} {H : Tree}
    (h : RtcRun gvCheck (gtEnc P J d) (Tree.fork Tree.tt H)) :
    ∃ hs, H = rhHist hs ∧ gcHeight d + 2 ≤ 2 * hs.length ∧
      hs.length ≤ 3 * (437 * (gcChkB P J d + 100) + 18) := by
  have hc := (gvCheck_accept_iff P J d).mp ⟨H, h⟩
  obtain ⟨hs, e, he⟩ := (gvCheck_iff P J d _).mp h
  rw [hc] at e he
  injection he with _ he
  obtain ⟨m, hm, hle⟩ := gcCheckT_upper P J d
  rw [hc] at hm
  obtain ⟨hs', e', l, u⟩ := gvHist_length hm
  cases (RhEval.det e e').2
  have hh := gcCheck_height hm
  exact ⟨hs, he, by omega, by omega⟩

/-- **The reversible checker's cost against the derivation.** On an accepted
derivation the reversible run costs at least about `957 × (gcHeight d + 2)`, and on
every code at most `7668 (437 (gcChkB P J d + 100) + 18) + 2901`. -/
theorem gvCheck_cost_deriv (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ c H, RxEv gvCheck (gtEnc P J d) (Tree.fork (gtBool (check P J d)) H) c ∧
      (check P J d = true → 1915 * (gcHeight d + 2) + 5802 ≤ 2 * c) ∧
      c ≤ 7668 * (437 * (gcChkB P J d + 100) + 18) + 2901 := by
  obtain ⟨m, hm, hle⟩ := gcCheckT_upper P J d
  obtain ⟨H, c, hc, l, u⟩ := gvHost_cost_bounds hm
  refine ⟨c + 2, H, ((RxEv.push _).seq hc).cast (by omega), fun hck => ?_, ?_⟩
  · rw [hck] at hm
    have := gcCheck_height hm
    omega
  · have : 7668 * m ≤ 7668 * (437 * (gcChkB P J d + 100) + 18) := Nat.mul_le_mul_left _ hle
    omega

end Gat
end TreeCalculus
