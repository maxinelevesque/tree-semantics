/-
# A growing high-second-budget family for the literal original bare bots

`r15Bare_family` classifies `gbsBareP k (r15BareFamilyBudget k)` for every
k. Both budgets are unbounded, the second exceeds the first, its actual
second query has a certificate within its budget, and its first self-query
has no certificate within k. Consequently the actual bot self-defects.
This region is disjoint from the old small-second/fixed-second window.

The construction uses the existing conclusion-size recurrence, together
with the target-independent runtime ceiling of the original search. Its
second budget has an all-one binary numeral of explicitly chosen length.
Nothing is changed in the checker, source code, or truth interpretation.
`r15Bare_validation_run` separately charges running the compiled certificate
acceptor. `r15Bare_first_failure_run` charges actual bot evaluation steps;
neither grade is identified with allocation, live storage, or output size.

Not proved here. This deliberately large-code family does not approach
the equal-budget diagonal. No eventual diagonal result, optimal proof-size
bound, efficient runtime, transformer-construction runtime, allocation or
storage bound is asserted. The original diagonal and its sufficient local
consistency proof-length gap remain named in `GatBare15Reduction`.
-/
import TreeCalculus.GatBare15Reduction
import TreeCalculus.GatSearchClosedBound
import TreeCalculus.GatSearchClosedOutput

namespace TreeCalculus
namespace Gat

/-- All-one binary values; their canonical numeral has exactly n+1 nodes. -/
def r15BareOnes : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * r15BareOnes n + 1

theorem r15BareOnes_ge (n : Nat) : n ≤ r15BareOnes n := by
  induction n with
  | zero => simp [r15BareOnes]
  | succ n ih => simp only [r15BareOnes]; omega

theorem r15BareOnes_pow (n : Nat) : r15BareOnes n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [r15BareOnes, Nat.pow_succ]; omega

/-- Only n levels of numeral fuel are needed for an n-bit all-one value. -/
theorem r15BareOnes_nf : ∀ (n f : Nat), n ≤ f →
    gpwNf f (r15BareOnes n) = Tree.num n
  | 0, 0, _ => rfl
  | 0, f + 1, _ => by simp [r15BareOnes, gpwNf, Tree.num]
  | n + 1, 0, h => by omega
  | n + 1, f + 1, h => by
    have hn : 2 * r15BareOnes n + 1 ≠ 0 := by omega
    have hm : (2 * r15BareOnes n + 1) % 2 = 1 := by omega
    have hd : (2 * r15BareOnes n + 1) / 2 = r15BareOnes n := by omega
    rw [r15BareOnes, gpwNf, gpwIfF hn, gpwIfT hm, hd,
      r15BareOnes_nf n f (by omega)] <;> rfl

theorem r15BareOnes_numeral (n : Nat) : gpwN (r15BareOnes n) = Tree.num n :=
  r15BareOnes_nf n _ (r15BareOnes_ge n)

theorem r15BareOnes_size (n : Nat) : (gpwN (r15BareOnes n)).size = n + 1 := by
  rw [r15BareOnes_numeral, gpwNum_size]

/-- Exponential value pays for a fixed linear multiple of the numeral length. -/
theorem r15BareOnes_margin (n : Nat) : 10 * (n + 10) ≤ r15BareOnes (n + 10) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have he : n + 1 + 10 = (n + 10) + 1 := by omega
    rw [he, r15BareOnes]
    omega

/-- Tree-semantic steps for just the original first search, independent of
the target's size and the second budget. -/
def r15BareSearchCost (k : Nat) : Nat :=
  gsc14SearchBound gpbAx.size (gpwN k).size k

/-- The negative first branch of the actual source, with all wrappers paid. -/
theorem r15Bare_first_ff_run {k j n : Nat} {Y : Tree}
    (h : Tree.EvalC gpwSearchT
      (gfbQuery gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) Tree.ff n) :
    ∃ m, m ≤ n + 3011 ∧ Tree.EvalC (gbsBareP k j) Y Tree.ff m := by
  obtain ⟨q, hq, hQ⟩ := gbsBareQ1_run gpwSearchT gpbAx k j Y
  have hc := Tree.EvalC.s (Tree.EvalC.k gpwSearchT Y) hQ h
  have hd := Tree.EvalC.s (Tree.EvalC.k (gbsBareD gpwSearchT gpbAx j) Y)
    hc (gbsBareD_ff gpwSearchT gpbAx j)
  have hp := Tree.EvalC.s hd (gpbI_run Y) (Tree.EvalC.k Tree.ff Y)
  exact ⟨_, by omega, hp⟩

theorem r15Bare_first_failure_run {k j : Nat} {Y : Tree}
    (hf : ¬ gpwPrv gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) :
    ∃ m, m ≤ r15BareSearchCost k + 3011 ∧
      Tree.EvalC (gbsBareP k j) Y Tree.ff m := by
  obtain ⟨n, hn⟩ := ((gpbSearch1_ff k _).2 hf).cost
  have hb := gsc14Search_cost hn
  simp only [gpwVal_N] at hb
  obtain ⟨m, hm, hr⟩ := r15Bare_first_ff_run hn
  exact ⟨m, by dsimp [r15BareSearchCost]; omega, hr⟩

/-- Every first query against DB fails by original S₁ soundness. -/
theorem r15Bare_DB_first_failure (k j : Nat) :
    ¬ gpwPrv gpbAx k (gpwEv gfbDB (gbsBareP k j) Tree.tt) := by
  intro hp
  obtain ⟨n, hn⟩ := gpwSound_prv gpbAx_true hp
  exact gpbTT_ne_FF (gpvAp_K hn)

/-- A concrete upper grade for a proof of P DB ff from the counted run. -/
def r15BareDBCertificateCost (k j : Nat) : Nat :=
  r15BareSearchCost k + 3011 + (gbsBareP k j).size + gfbDB.size + 8

theorem r15Bare_DB_certificate (k j : Nat) :
    gpwPrv gpbAx (r15BareDBCertificateCost k j) (r15BareSecond k j) := by
  obtain ⟨n, hn, hr⟩ := r15Bare_first_failure_run (r15Bare_DB_first_failure k j)
  exact gpwPrv_mono (by dsimp [r15BareDBCertificateCost]; omega) (gpwPrv_run hr)

/-- The local consistency obligations are inhabited actual original-S₁
theorems; the displayed grade includes the negative search execution. -/
theorem r15Bare_local_certificate (k j : Nat) (hDB : 2 * gfbDB.size + 9 ≤ j) :
    gpwPrv gpbAx (r15BareDBCertificateCost k j + r15BareForwardCost k j)
      (r15BareLocalCon k j) :=
  r15Bare_second_to_local hDB (r15Bare_DB_certificate k j)

/-- A syntactic obstruction for the first query, independent of soundness. -/
theorem r15Bare_first_large_code {k j : Nat}
    (hs : gsc14Out gpbAx.size k < (gbsBareP k j).size) :
    ¬ gpwPrv gpbAx k (r15BareFirst k j) := by
  rintro ⟨t, c, ht, hc⟩
  have ho := gsc14Closed_conclusion ht hc
  simp only [r15BareFirst, gpwEv, Tree.size] at ho
  omega

/-- The chosen bit length pays for both the syntax obstruction and the real
negative first-search execution used to certify the second query. -/
def r15BareFamilyBase (k : Nat) : Nat :=
  gsc14Out gpbAx.size k + r15BareSearchCost k + gbsBarePc +
    2 * (gpwN k).size + gfbDB.size + k + 4000

def r15BareFamilyBits (k : Nat) : Nat := r15BareFamilyBase k + 10

def r15BareFamilyBudget (k : Nat) : Nat := r15BareOnes (r15BareFamilyBits k)

theorem r15Bare_family_budget_formula (k : Nat) :
    r15BareFamilyBudget k + 1 = 2 ^ r15BareFamilyBits k := r15BareOnes_pow _

/-- Both budgets grow; in particular this is never a small-second instance. -/
theorem r15Bare_family_budget_gt (k : Nat) : k < r15BareFamilyBudget k := by
  have h := r15BareOnes_ge (r15BareFamilyBits k)
  dsimp [r15BareFamilyBudget, r15BareFamilyBits, r15BareFamilyBase] at *
  omega

theorem r15Bare_family_large_code (k : Nat) :
    gsc14Out gpbAx.size k < (gbsBareP k (r15BareFamilyBudget k)).size := by
  have hn : (gpwN (r15BareFamilyBudget k)).size = r15BareFamilyBits k + 1 :=
    r15BareOnes_size _
  rw [gbsBareP_size, hn]
  dsimp [r15BareFamilyBits, r15BareFamilyBase]
  omega

/-- Keep the linear arithmetic independent of compiled source definitions and
the enormous all-one budget numeral. -/
theorem r15Bare_family_certificate_arith (O R P N D k j : Nat)
    (h : 10 * (O + R + P + 2 * N + D + k + 4000 + 10) ≤ j) :
    R + 3011 + (P + 2 * N + 3 * ((O + R + P + 2 * N + D + k + 4000 + 10) + 1)) +
      D + 8 ≤ j := by
  let b := O + R + P + 2 * N + D + k + 4000 + 10
  let s := R + P + 2 * N + D
  have hc : 3011 + 11 ≤ 4000 + 10 := by decide +kernel
  have hs : R + 3011 + (P + 2 * N) + D + 11 ≤ b := by
    calc
      R + 3011 + (P + 2 * N) + D + 11 = s + (3011 + 11) := by
        dsimp only [s]
        ac_rfl
      _ ≤ s + (4000 + 10) := Nat.add_le_add_left hc s
      _ ≤ (s + (4000 + 10)) + (O + k) := Nat.le_add_right _ _
      _ = b := by
        dsimp only [s, b]
        ac_rfl
  change R + 3011 + (P + 2 * N + 3 * (b + 1)) + D + 8 ≤ j
  calc
    R + 3011 + (P + 2 * N + 3 * (b + 1)) + D + 8 =
        (R + 3011 + (P + 2 * N) + D + 11) + 3 * b := by
      simp only [Nat.mul_add, Nat.mul_one]
      rw [show (11 : Nat) = 3 + 8 from rfl]
      ac_rfl
    _ ≤ b + 3 * b := Nat.add_le_add_right hs (3 * b)
    _ = 4 * b := by
      rw [show (4 : Nat) = 1 + 3 from rfl, Nat.add_mul, Nat.one_mul]
    _ ≤ 10 * b := Nat.mul_le_mul_right b (by decide +kernel : 4 ≤ 10)
    _ ≤ j := h

/-- The actual second self-query is affordable, despite failure of the first. -/
theorem r15Bare_family_second (k : Nat) :
    gpwPrv gpbAx (r15BareFamilyBudget k) (r15BareSecond k (r15BareFamilyBudget k)) := by
  have hm := r15BareOnes_margin (r15BareFamilyBase k)
  have hn : (gpwN (r15BareFamilyBudget k)).size = r15BareFamilyBits k + 1 :=
    r15BareOnes_size _
  apply gpwPrv_mono _ (r15Bare_DB_certificate k (r15BareFamilyBudget k))
  dsimp only [r15BareDBCertificateCost]
  rw [gbsBareP_size, hn]
  change 10 * r15BareFamilyBits k ≤ r15BareFamilyBudget k at hm
  exact r15Bare_family_certificate_arith (gsc14Out gpbAx.size k)
    (r15BareSearchCost k) gbsBarePc (gpwN k).size gfbDB.size k
    (r15BareFamilyBudget k) hm

/-- End-to-end, inhabited classification at every first budget. -/
theorem r15Bare_family (k : Nat) :
    k < r15BareFamilyBudget k ∧
      ¬ gpwPrv gpbAx k (r15BareFirst k (r15BareFamilyBudget k)) ∧
      gpwPrv gpbAx (r15BareFamilyBudget k) (r15BareSecond k (r15BareFamilyBudget k)) ∧
      Tree.Eval (gbsBareP k (r15BareFamilyBudget k))
        (gbsBareP k (r15BareFamilyBudget k)) Tree.ff := by
  have hf := r15Bare_first_large_code (r15Bare_family_large_code k)
  refine ⟨r15Bare_family_budget_gt k, hf, r15Bare_family_second k, ?_⟩
  exact (gbsBareP_defect_iff k _ _).2 (fun h => hf h.1)

/-- The new family's defection has a counted original-source execution. -/
theorem r15Bare_family_run (k : Nat) :
    ∃ n, n ≤ r15BareSearchCost k + 3011 ∧
      Tree.EvalC (gbsBareP k (r15BareFamilyBudget k))
        (gbsBareP k (r15BareFamilyBudget k)) Tree.ff n :=
  r15Bare_first_failure_run (r15Bare_first_large_code (r15Bare_family_large_code k))

/-- Every finite lower bound is attained by both coordinates of this family. -/
theorem r15Bare_family_unbounded (N : Nat) :
    ∃ k j, N ≤ k ∧ N ≤ j ∧ j = r15BareFamilyBudget k ∧
      gpwPrv gpbAx j (r15BareSecond k j) ∧
      Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.ff := by
  have h := r15Bare_family N
  have hj := h.1
  exact ⟨N, r15BareFamilyBudget N, Nat.le_refl _, by omega, rfl, h.2.2.1, h.2.2.2⟩

/-- The old small-second hypothesis cannot explain this new family. This is
an obstruction to that hypothesis, not to the original diagonal behavior. -/
theorem r15Bare_family_outside_old_window (k : Nat) :
    ¬ (2 * (r15BareFamilyBudget k +
      10000 * ((gbsBareP k (r15BareFamilyBudget k)).size + gfbDB.size) +
      100 * (gpwB k + gpwB (r15BareFamilyBudget k)) + 1000000) +
      1700 * (gfbDB.size + (gbsBareP k (r15BareFamilyBudget k)).size + 7) +
      1800 * gpwB k + 3192000 ≤ k) := by
  have h := r15Bare_family_budget_gt k
  omega

/-- The alternative output-size route also has a precise diagonal limit.
For all sufficiently large k its sufficient large-code guard is false;
this says nothing about the bot's answer at those diagonal budgets. -/
theorem r15Bare_output_guard_diagonal_impossible {k : Nat} (hk : gbsBarePc + 5 ≤ k) :
    ¬ (gsc14Out gpbAx.size k < (gbsBareP k k).size) := by
  have hn := gpwN_size k
  have hb := gbkB_le k
  have h100 : 100 ≤ 100 ^ (k + 1) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 100) (by omega : 1 ≤ k + 1)
    simpa using h
  have hpow : 1 ≤ 2 ^ (3 ^ k) := Nat.pow_pos (by omega)
  have hf : 100 ≤ gsc14Factor k :=
    Nat.le_trans h100 (Nat.le_mul_of_pos_right _ hpow)
  have hm := Nat.mul_le_mul_left (gpbAx.size + k + 2) hf
  rw [gbsBareP_size]
  dsimp only [gsc14Out]
  omega

/-- Original compiled acceptor runtime for any size-bounded certificate. -/
theorem r15Bare_validation_cost {kN t s r : Tree} {b n : Nat} (ht : t.size ≤ b)
    (h : Tree.EvalC gpwCT (.fork gpbAx (.fork kN (.fork t s))) r n) :
    n ≤ 437 * gsc14AcceptBound gpbAx.size kN.size b + 18 := by
  have ha := gsc14Accept_bound gpbAx kN t s kN.size b (Nat.le_refl _) ht
  obtain ⟨q, w, hc, hq⟩ := ha.toRunC
  have hv : Tree.gcVarsLe 30 gpwAccF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 11) (body := gpwAccF) rfl hc
  obtain ⟨_, hn⟩ := Tree.EvalC.det h he
  subst n
  have hm := Nat.mul_le_mul_left 437 hq
  omega

/-- Every certificate returned by either reduction can be checked by the
unchanged compiled acceptor, with a size-only semantic-step ceiling. -/
theorem r15Bare_validation_run {b : Nat} {s t : Tree}
    (ht : gpwChk gpbAx .leaf t = some (s, t.size)) (hb : t.size ≤ b) :
    ∃ n, Tree.EvalC gpwCT (.fork gpbAx (.fork (gpwN b) (.fork t s))) Tree.tt n ∧
      n ≤ 437 * gsc14AcceptBound gpbAx.size (gpwN b).size b + 18 := by
  have hv : Tree.Eval gpwCT (.fork gpbAx (.fork (gpwN b) (.fork t s))) Tree.tt :=
    gpwCT_tt.2 ⟨t.size, gpwR_of_chk _ _ _ _ _ ht, by rw [gpwVal_N]; exact hb⟩
  obtain ⟨n, hn⟩ := hv.cost
  exact ⟨n, hn, r15Bare_validation_cost hb hn⟩

end Gat
end TreeCalculus
