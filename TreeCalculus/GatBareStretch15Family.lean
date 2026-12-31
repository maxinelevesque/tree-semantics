/-
# Compactly stretched, witnessed budgets for the original bare bot

UNCOMPILED checkpoint. Imports only the reviewed parent and the owned Core.
For every first budget k the second numeral has bit length
`k + gpwSearchT.size + gpwB (r15BareStretchBase k) + 10`.
The earlier sibling construction uses a bit length linear in the full search
runtime ceiling and general conclusion-size ceiling. Here that runtime
ceiling occurs only through its binary length; the linear program-name
obstruction replaces the general conclusion-size ceiling entirely.

The second search has an actual original-S₁ certificate within its own
budget, and the first search fails. Thus the defection proof is not merely
an empty-budget or failed-second-search example. Both budgets are unbounded.

Not proved here. This remains asymmetric. Literal eventual equal-budget
defection and an infinite equal-budget subclass remain open. The displayed
search cost is an upper bound on actual Tree.EvalC steps; the certificate
grade counts stored tree nodes. No allocation, live storage, compiled
checker-time bound, or efficient witness construction is claimed.
-/
import TreeCalculus.GatBareStretch15Core
import TreeCalculus.GatSearchClosedBound

namespace TreeCalculus
namespace Gat

def r15BareStretchOnes : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * r15BareStretchOnes n + 1

theorem r15BareStretch_ones_ge (n : Nat) : n ≤ r15BareStretchOnes n := by
  induction n with
  | zero => simp [r15BareStretchOnes]
  | succ n ih => simp only [r15BareStretchOnes]; omega

theorem r15BareStretch_ones_pow (n : Nat) :
    r15BareStretchOnes n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [r15BareStretchOnes, Nat.pow_succ]; omega

theorem r15BareStretch_ones_nf : ∀ n f, n ≤ f →
    gpwNf f (r15BareStretchOnes n) = Tree.num n
  | 0, 0, _ => rfl
  | 0, f + 1, _ => by simp [r15BareStretchOnes, gpwNf, Tree.num]
  | n + 1, 0, h => by omega
  | n + 1, f + 1, h => by
    have hn : 2 * r15BareStretchOnes n + 1 ≠ 0 := by omega
    have hm : (2 * r15BareStretchOnes n + 1) % 2 = 1 := by omega
    have hd : (2 * r15BareStretchOnes n + 1) / 2 = r15BareStretchOnes n := by omega
    rw [r15BareStretchOnes, gpwNf, gpwIfF hn, gpwIfT hm, hd,
      r15BareStretch_ones_nf n f (by omega)] <;> rfl

theorem r15BareStretch_ones_size (n : Nat) :
    (gpwN (r15BareStretchOnes n)).size = n + 1 := by
  rw [gpwN, r15BareStretch_ones_nf n _ (r15BareStretch_ones_ge n), gpwNum_size]

/-- A representation-specific value bound, independent of evaluator fuel. -/
theorem r15BareStretch_value_bits (t : Tree) : gpwVal t + 1 ≤ 2 ^ t.size := by
  induction t with
  | leaf => decide
  | stem t ih => simp only [gpwVal, Tree.size, Nat.pow_succ]; omega
  | fork a b ia ib =>
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show b.size + 1 ≤ (Tree.fork a b).size by simp only [Tree.size]; omega)
    have hb : 2 * gpwVal b + 2 ≤ 2 ^ (b.size + 1) := by
      rw [Nat.pow_succ]
      omega
    simp only [gpwVal]
    omega

theorem r15BareStretch_value_bound (n : Nat) : n + 1 ≤ 2 ^ gpwB n := by
  have h := r15BareStretch_value_bits (gpwN n)
  rw [gpwVal_N] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) (gpwN_size n))

theorem r15BareStretch_ones_margin (a : Nat) :
    10 * (a + 10) ≤ r15BareStretchOnes (a + 10) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [show a + 1 + 10 = (a + 10) + 1 by omega, r15BareStretchOnes]
    omega

def r15BareStretchSearchCost (k : Nat) : Nat :=
  gsc14SearchBound gpbAx.size (gpwN k).size k

/-- Wrapper costs of the actual original negative first branch. -/
theorem r15BareStretch_first_ff_run {k j n : Nat} {Y : Tree}
    (h : Tree.EvalC gpwSearchT
      (gfbQuery gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) Tree.ff n) :
    ∃ m, m ≤ n + 3011 ∧ Tree.EvalC (gbsBareP k j) Y Tree.ff m := by
  obtain ⟨q, hq, hQ⟩ := gbsBareQ1_run gpwSearchT gpbAx k j Y
  have hc := Tree.EvalC.s (Tree.EvalC.k gpwSearchT Y) hQ h
  have hd := Tree.EvalC.s (Tree.EvalC.k (gbsBareD gpwSearchT gpbAx j) Y)
    hc (gbsBareD_ff gpwSearchT gpbAx j)
  have hp := Tree.EvalC.s hd (gpbI_run Y) (Tree.EvalC.k Tree.ff Y)
  exact ⟨_, by omega, hp⟩

theorem r15BareStretch_failure_run {k j : Nat} {Y : Tree}
    (hf : ¬ gpwPrv gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) :
    ∃ m, m ≤ r15BareStretchSearchCost k + 3011 ∧
      Tree.EvalC (gbsBareP k j) Y Tree.ff m := by
  obtain ⟨n, hn⟩ := ((gpbSearch1_ff k _).2 hf).cost
  have hb := gsc14Search_cost hn
  simp only [gpwVal_N] at hb
  obtain ⟨m, hm, hr⟩ := r15BareStretch_first_ff_run hn
  exact ⟨m, by dsimp [r15BareStretchSearchCost]; omega, hr⟩

def r15BareStretchBase (k : Nat) : Nat :=
  r15BareStretchSearchCost k + 3011 + gbsBarePc +
    2 * (gpwN k).size + gfbDB.size + 8

/-- Only binary length of the search ceiling is used as numeral length. -/
def r15BareStretchBits (k : Nat) : Nat :=
  k + gpwSearchT.size + gpwB (r15BareStretchBase k) + 10

def r15BareStretchBudget (k : Nat) : Nat :=
  r15BareStretchOnes (r15BareStretchBits k)

theorem r15BareStretch_budget_formula (k : Nat) :
    r15BareStretchBudget k + 1 = 2 ^ r15BareStretchBits k :=
  r15BareStretch_ones_pow _

theorem r15BareStretch_budget_gt (k : Nat) : k < r15BareStretchBudget k := by
  have h := r15BareStretch_ones_ge (r15BareStretchBits k)
  dsimp [r15BareStretchBudget, r15BareStretchBits] at *
  omega

set_option maxRecDepth 8192 in
/-- Exponential numeral value pays the runtime ceiling and its own source
copies. Both inequalities are inhabited by the same explicitly chosen j. -/
theorem r15BareStretch_budget_pays (k : Nat) :
    r15BareStretchBase k + 3 * (r15BareStretchBits k + 1) ≤
      r15BareStretchBudget k := by
  -- Prove the arithmetic before instantiating the very large closed trees.
  have pays : ∀ (M Q K S : Nat), M + 1 ≤ 2 ^ Q →
      M + 3 * (K + S + Q + 10 + 1) ≤ r15BareStretchOnes (K + S + Q + 10) := by
    intro M Q K S hv
    let B := K + S + Q + 10
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show Q + 2 ≤ B by dsimp only [B]; omega)
    have hpow : 4 * (M + 1) ≤ 2 ^ B := by
      calc
        _ ≤ 4 * 2 ^ Q := Nat.mul_le_mul_left 4 hv
        _ = 2 ^ (Q + 2) := by
          simp only [Nat.pow_succ]
          omega
        _ ≤ _ := hp
    have he := r15BareStretch_ones_pow B
    have hm := r15BareStretch_ones_margin (K + S + Q)
    change 10 * B ≤ r15BareStretchOnes B at hm
    have hn : 10 ≤ B := by dsimp only [B]; omega
    change M + 3 * (B + 1) ≤ r15BareStretchOnes B
    omega
  exact pays (r15BareStretchBase k) (gpwB (r15BareStretchBase k)) k
    gpwSearchT.size (r15BareStretch_value_bound (r15BareStretchBase k))

theorem r15BareStretch_family_obstruction (k : Nat) :
    max gpwSearchT.size k < (gbsBareP k (r15BareStretchBudget k)).size := by
  have hn : (gpwN (r15BareStretchBudget k)).size = r15BareStretchBits k + 1 :=
    r15BareStretch_ones_size _
  rw [gbsBareP_size, hn]
  have hm : max gpwSearchT.size k ≤ gpwSearchT.size + k := by omega
  dsimp [r15BareStretchBits]
  omega

/-- The positive certificate is obtained from the actual DB run, while
the adversarial first query fails by the new linear obstruction. -/
theorem r15BareStretch_family_second (k : Nat) :
    gpwPrv gpbAx (r15BareStretchBudget k)
      (r15BareStretchSecond k (r15BareStretchBudget k)) := by
  have hf : ¬ gpwPrv gpbAx k
      (gpwEv gfbDB (gbsBareP k (r15BareStretchBudget k)) Tree.tt) := by
    intro hp
    obtain ⟨n, hn⟩ := gpwSound_prv gpbAx_true hp
    exact gpbTT_ne_FF (gpvAp_K hn)
  obtain ⟨n, hn, hr⟩ := r15BareStretch_failure_run hf
  apply gpwPrv_mono _ (gpwPrv_run hr)
  have hs : (gpwN (r15BareStretchBudget k)).size = r15BareStretchBits k + 1 :=
    r15BareStretch_ones_size _
  have hb := r15BareStretch_budget_pays k
  rw [gbsBareP_size, hs]
  dsimp only [r15BareStretchBase] at hb
  omega

/-- Literal run-certificate encoding and exact stored size, on the very same
positive second-query family. The run cost and certificate grade are separate. -/
theorem r15BareStretch_family_second_checked (k : Nat) :
    ∃ n, let P := gbsBareP k (r15BareStretchBudget k)
      let t := gpwPRun (Tree.num n) P gfbDB
      Tree.EvalC P gfbDB Tree.ff n ∧
        n ≤ r15BareStretchSearchCost k + 3011 ∧
        gpwChk gpbAx .leaf t = some (r15BareStretchSecond k
          (r15BareStretchBudget k), t.size) ∧
        t.size = n + P.size + gfbDB.size + 8 ∧
        t.size ≤ r15BareStretchBudget k := by
  have hf : ¬ gpwPrv gpbAx k
      (gpwEv gfbDB (gbsBareP k (r15BareStretchBudget k)) Tree.tt) := by
    intro hp
    obtain ⟨n, hn⟩ := gpwSound_prv gpbAx_true hp
    exact gpbTT_ne_FF (gpvAp_K hn)
  obtain ⟨n, hn, hr⟩ := r15BareStretch_failure_run hf
  have hv : Tree.ap (gpwFuel (Tree.num n))
      (gbsBareP k (r15BareStretchBudget k)) gfbDB = some Tree.ff := by
    rw [gpwFuel_num]
    exact hr.ap
  have hR : GpwChkR gpbAx .leaf
      (gpwPRun (Tree.num n) (gbsBareP k (r15BareStretchBudget k)) gfbDB)
      (r15BareStretchSecond k (r15BareStretchBudget k)) _ := .run hv
  have he := gpwR_size hR rfl
  have hc := gpwChk_of_R hR
  rw [he] at hc
  refine ⟨n, hr, hn, hc, ?_, ?_⟩
  · simp only [gpwPRun, Tree.size, gpwNum_size]
    omega
  · have hs : (gpwN (r15BareStretchBudget k)).size = r15BareStretchBits k + 1 :=
      r15BareStretch_ones_size _
    have hb := r15BareStretch_budget_pays k
    simp only [gpwPRun, Tree.size, gpwNum_size]
    rw [gbsBareP_size, hs]
    dsimp only [r15BareStretchBase] at hb
    omega

theorem r15BareStretch_family (k : Nat) :
    k < r15BareStretchBudget k ∧
      ¬ gpwPrv gpbAx k (r15BareStretchFirst k (r15BareStretchBudget k)) ∧
      gpwPrv gpbAx (r15BareStretchBudget k)
        (r15BareStretchSecond k (r15BareStretchBudget k)) ∧
      Tree.Eval (gbsBareP k (r15BareStretchBudget k))
        (gbsBareP k (r15BareStretchBudget k)) Tree.ff := by
  have ho := r15BareStretch_family_obstruction k
  exact ⟨r15BareStretch_budget_gt k, r15BareStretch_first_failure ho,
    r15BareStretch_family_second k, r15BareStretch_defect ho⟩

theorem r15BareStretch_family_unbounded (N : Nat) :
    ∃ k j, N ≤ k ∧ N ≤ j ∧
      gpwPrv gpbAx j (r15BareStretchSecond k j) ∧
      ¬ gpwPrv gpbAx k (r15BareStretchFirst k j) ∧
      Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.ff := by
  have h := r15BareStretch_family N
  exact ⟨N, r15BareStretchBudget N, Nat.le_refl _, by omega,
    h.2.2.1, h.2.1, h.2.2.2⟩

/-- The old small-second regime cannot account for even one member. -/
theorem r15BareStretch_outside_old_window (k : Nat) :
    ¬ (2 * (r15BareStretchBudget k +
      10000 * ((gbsBareP k (r15BareStretchBudget k)).size + gfbDB.size) +
      100 * (gpwB k + gpwB (r15BareStretchBudget k)) + 1000000) +
      1700 * (gfbDB.size + (gbsBareP k (r15BareStretchBudget k)).size + 7) +
      1800 * gpwB k + 3192000 ≤ k) := by
  have h := r15BareStretch_budget_gt k
  omega

/-- Precise limit of the structural route: eventually its diagonal guard
is false. This does not imply diagonal cooperation. -/
theorem r15BareStretch_diagonal_guard_fails {k : Nat}
    (hk : 2 * gbsBarePc + 1600 ≤ k) :
    ¬ (max gpwSearchT.size k < (gbsBareP k k).size) := by
  have hl := gpwLogThr (Q := 5) (gpwB_sq k) (show 64 * 5 * 5 ≤ k by omega)
  have hn := gpwN_size k
  have hm : k ≤ max gpwSearchT.size k := Nat.le_max_right _ _
  rw [gbsBareP_size]
  omega

/-- The constructive run route has its own lower bound. This concerns a
run against DB, not self-play, and follows from the old checker's genuine
bounded-Löb obstruction applied to that run's explicit certificate grade. -/
theorem r15BareStretch_DB_run_lower {k j n : Nat}
    (hDB : 2 * gfbDB.size + 9 ≤ j)
    (hr : Tree.EvalC (gbsBareP k j) gfbDB Tree.ff n) :
    k < 2 * (n + (gbsBareP k j).size + gfbDB.size + 8 +
      10000 * ((gbsBareP k j).size + gfbDB.size) +
      100 * (gpwB k + gpwB j) + 1000000) +
      1700 * (gfbDB.size + (gbsBareP k j).size + 7) +
      1800 * gpwB k + 3192000 := by
  apply Nat.lt_of_not_le
  intro hk
  exact gbsBareP_noCheapDB hDB hk (gpwPrv_run hr)

def r15BareStretchRuntimeConst : Nat :=
  21702 * (gbsBarePc + gfbDB.size) + 5203916

def r15BareStretchRuntimeThreshold : Nat :=
  4 * r15BareStretchRuntimeConst + 64 * 221420 * 221420 +
    2 * gfbDB.size + 9

set_option maxRecDepth 8192 in
/-- Every actual diagonal-source execution against DB takes more than k/4
steps beyond this explicit threshold. It is therefore not a sublinear
runtime method for constructing local consistency certificates. This gives
no lower bound on *all* proofs of the second query. -/
theorem r15BareStretch_diagonal_DB_run_quarter {k n : Nat}
    (hk : r15BareStretchRuntimeThreshold ≤ k)
    (hr : Tree.EvalC (gbsBareP k k) gfbDB Tree.ff n) : k < 4 * n := by
  have split_threshold : ∀ C D K : Nat,
      4 * C + 64 * 221420 * 221420 + 2 * D + 9 ≤ K →
      2 * D + 9 ≤ K ∧ 64 * 221420 * 221420 ≤ K := by
    intro C D K h
    omega
  have finish : ∀ P D B N K R : Nat, R ≤ B →
      4 * (21702 * (P + D) + 5203916) + 64 * 221420 * 221420 + 2 * D + 9 ≤ K →
      2 * 221420 * B ≤ K →
      K < 2 * (N + (P + 2 * R + 3 * R) + D + 8 +
        10000 * ((P + 2 * R + 3 * R) + D) +
        100 * (B + B) + 1000000) +
        1700 * (D + (P + 2 * R + 3 * R) + 7) + 1800 * B + 3192000 → K < 4 * N := by
    intro P D B N K R hnum hthreshold hlog hlower
    omega
  have hparts := split_threshold r15BareStretchRuntimeConst gfbDB.size k hk
  have hlog := gpwLogThr (Q := 221420) (gpwB_sq k)
    hparts.2
  have hl := r15BareStretch_DB_run_lower hparts.1 hr
  have hn := gpwN_size k
  rw [gbsBareP_size] at hl
  exact finish gbsBarePc gfbDB.size (gpwB k) n k (gpwN k).size hn hk hlog hl

end Gat
end TreeCalculus
