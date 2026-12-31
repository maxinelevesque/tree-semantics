/-
# Why simulating a proof-based bot times out: a lower bound on the cost of the proof search

A grounded simulator (`GatArenaBots`) that simulates FairBot or PrudentBot
waits for their proof search. Round 9's search tree `gpwSearchT` enumerates
all trees of size at most its budget, built by a loop over a binary counter;
here the cost of every run is bounded below by the counter's value, through
`GatCostSim`'s exact cost of compiled first-order code:

* every counted run of the list-builder `gpwAllF` on a numeral of value `v`
  weighs at least `181 v` (`garAll_w`): one recursive call per decrement,
  each a call node of weight at least `18 + 163`;
* so every run of the search on a query with budget numeral `kN` costs at
  least `181 · gpwVal kN + 18` tree steps (`garSearch_cost`);
* so every run of FairBot `gpbFB k` and of PrudentBot `gpbP k k' K`, on any
  opponent, costs more than `181 k + 18` (`garFB_cost`, `garPB_cost`).

The bound is linear in the budget `k`, while the search's true cost is far
larger (it enumerates doubly exponentially many trees); linear suffices here,
since the games take `k` astronomically large and the simulator's budget
below `k`.

* `garRunC_run`                    a counted run is a run
* **`garAll_w`**, `garSearch_w`, **`garSearch_cost`**   the search's cost, from below
* **`garFB_cost`**, **`garPB_cost`**   FairBot's and PrudentBot's runs, from below

Not proved here. No lower bound beyond linear in `k`. Round 13 supplies
unconditional recursive upper bounds for the same search and for FairBot
and PrudentBot in `GatSearchUpperBound`, `GatSearchUpperBot`, and
`GatSearchUpperPrudent`; no simplified size-only formula or exact arena
crossover follows.
-/
import TreeCalculus.GatArenaBots

namespace TreeCalculus
namespace Gat

theorem garRunC_run {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k n : Nat}
    (h : Tree.gcRunC P env e r k n) : Tree.Run P env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ hf _ ih1 ih2 => exact .call ih1 hf ih2

/-- **The list of all small trees weighs at least `181` per unit of the bound.** -/
theorem garAll_w : ∀ (v : Nat) (kN : Tree), gpwVal kN = v →
    ∀ (r : Tree) (k n : Nat), Tree.gcRunC gpwProg [kN] gpwAllF r k n → 181 * v ≤ n
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | v + 1, kN, hv, r, k, n, h => by
    have hz : gpwZeroB kN = false := by rw [gpwZeroB_eq]; simp [hv]
    have zr : Tree.Run gpwProg [kN] (.call 4 (.var 0)) Tree.leaf := by
      have h0 := Tree.Run.call (P := gpwProg) (env := [kN]) (f := 4) (e := .var 0)
        (Tree.Run.var rfl) rfl (gpwZero_run kN)
      rw [hz] at h0
      exact h0
    unfold gpwAllF at h
    cases h with
    | caseLeaf h1 h2 =>
      cases h2 with
      | call ha hf hb =>
        cases ha with
        | call ha2 hf2 hb2 =>
          have e18 : gpwProg[18]? = some gpwAllF := rfl
          rw [e18] at hf2
          cases hf2
          have ed := Tree.Run.det (garRunC_run ha2)
            (Tree.Run.call (Tree.Run.var rfl) rfl (gpwDec_run kN))
          subst ed
          have ih := garAll_w v (gpwDec kN) (by rw [gpwDec_val]; omega) _ _ _ hb2
          omega
    | caseStem h1 _ =>
      have e := Tree.Run.det (garRunC_run h1) zr
      cases e
    | caseFork h1 _ =>
      have e := Tree.Run.det (garRunC_run h1) zr
      cases e

/-- The search weighs at least `181` per unit of its budget. -/
theorem garSearch_w {A kN s r : Tree} {k n : Nat}
    (h : Tree.gcRunC gpwProg [.fork A (.fork kN s)] gpwSearchF r k n) : 181 * gpwVal kN ≤ n := by
  unfold gpwSearchF at h
  cases h with
  | caseLeaf h1 _ => cases h1 with | var hv => simp at hv
  | caseStem h1 _ => cases h1 with | var hv => simp at hv
  | caseFork h1 h2 =>
    cases h1 with
    | var hv =>
      simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      cases h2 with
      | caseLeaf h3 _ => cases h3 with | var hv => simp at hv
      | caseStem h3 _ => cases h3 with | var hv => simp at hv
      | caseFork h3 h4 =>
        cases h3 with
        | var hv =>
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          cases h4 with
          | call ha hf hb =>
            cases ha with
            | fork _ h6 =>
              cases h6 with
              | fork _ h8 =>
                cases h8 with
                | fork _ h10 =>
                  cases h10 with
                  | call ha' hf' hb' =>
                    cases ha' with
                    | var hv =>
                      simp at hv
                      subst hv
                      have e18 : gpwProg[18]? = some gpwAllF := rfl
                      rw [e18] at hf'
                      cases hf'
                      have := garAll_w _ _ rfl _ _ _ hb'
                      omega

/-- **Every run of the search costs at least `181 · gpwVal kN + 18` steps.** -/
theorem garSearch_cost {A kN s r : Tree} {m : Nat}
    (h : Tree.EvalC gpwSearchT (.fork A (.fork kN s)) r m) : 181 * gpwVal kN + 18 ≤ m := by
  have hr := (gpwSearchT_run _ _).2 h.eval
  obtain ⟨k, n, hc⟩ := Tree.gcRunC_of_run hr
  have he : Tree.EvalC gpwSearchT (.fork A (.fork kN s)) r (n + 18) :=
    gcEntry_sim (f := 20) (body := gpwSearchF) rfl hc
  have e := (Tree.EvalC.det h he).2
  have := garSearch_w hc
  omega

/-- **Every run of FairBot `gpbFB k`, on any opponent, costs more than `181 k + 18`.** -/
theorem garFB_cost (k : Nat) {Y r : Tree} {m : Nat} (h : Tree.EvalC (gpbFB k) Y r m) :
    181 * k + 18 < m := by
  unfold gpbFB gfbFOf gfbComp at h
  cases h with
  | s h1 h2 h3 =>
    cases h1
    obtain ⟨e, -⟩ := Tree.EvalC.det h2 (gfbQ_run gpwSearchT gpbAx k Y)
    subst e
    have := garSearch_cost h3
    rw [gpwVal_N] at this
    omega

/-- **Every run of PrudentBot `gpbP k k' K`, on any opponent, costs more than `181 k + 18`.** -/
theorem garPB_cost (k k' K : Nat) {Y r : Tree} {m : Nat} (h : Tree.EvalC (gpbP k k' K) Y r m) :
    181 * k + 18 < m := by
  unfold gpbP gpbPBOf at h
  cases h with
  | s h1 h2 h3 =>
    unfold gpbP1 gfbComp at h1
    cases h1 with
    | s h4 h5 h6 =>
      unfold gpbC1 gfbComp at h5
      cases h5 with
      | s h7 h8 h9 =>
        cases h7
        obtain ⟨n, -, hq⟩ := gpbQ1_run gpwSearchT gpbAx k k' K Y
        obtain ⟨e, -⟩ := Tree.EvalC.det h8 hq
        subst e
        have := garSearch_cost h9
        rw [gpwVal_N] at this
        omega

end Gat
end TreeCalculus
