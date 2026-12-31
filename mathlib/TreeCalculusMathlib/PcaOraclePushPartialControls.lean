/-
# Missing-answer controls and a partial-oracle composition benchmark

The two-query echo is an exact implementation of ANY partial Nat-valued
oracle in itself. Iterating this actual compiler preserves the whole partial
result, including every hole, while multiplying successful query occurrences
by 2 at each stage. The example therefore applies beyond total Boolean
oracles and beyond implementations that only return zero.

`popPartialForward_control` separates forward graph inclusion from whole
partial correctness. `popPartialMissing_control` makes a discarded query
block under the nowhere-defined oracle but return zero under the total zero
oracle. Neither statement decides at runtime that an answer will never arrive.

Not proved here. No cost is assigned to a completed infinite wait. The tariff
is an explicit abstract answered-query model, and its program-specific bill
is not a physical cost of a noncomputable oracle.
-/
import TreeCalculusMathlib.PcaOraclePushPartialSubstitution

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popPartialNowhere : Nat →. Nat := fun _ => Part.none

def popPartialZero : Nat →. Nat := fun _ => Part.some 0

def popPartialAt (a r : Nat) : Nat →. Nat :=
  fun n => if n = a then Part.some r else Part.none

def popPartialDiscard : popCode := .comp .zero .oracle

theorem popPartialMissing_control (n : Nat) :
    popPartialExec popPartialZero popPartialDiscard n 0 2 [(n, 0)] ∧
    (¬ ∃ r, r ∈ popPartialEval popPartialNowhere popPartialDiscard n) ∧
      popPartialEval popPartialZero popPartialDiscard n = Part.some 0 := by
  have ht : popPartialExec popPartialZero popPartialDiscard n 0 2 [(n, 0)] := by
    simpa only [popPartialDiscard, List.append_nil] using popPartialExec.comp
      (popPartialExec.oracle (O := popPartialZero) (n := n) (Part.mem_some 0))
      (popPartialExec.zero (O := popPartialZero) 0)
  exact ⟨ht, by simp [popPartialDiscard, popPartialEval, popPartialNowhere],
    Part.eq_some_iff.mpr (popPartialExec_sound ht)⟩

theorem popPartialMissing_no_run (n r w : Nat) (qs : List (Nat × Nat)) :
    ¬ popPartialExec popPartialNowhere popPartialDiscard n r w qs := by
  intro h
  exact (popPartialMissing_control n).2.1 ⟨r, popPartialExec_sound h⟩

/-- No answer and false/zero cannot share a value-preserving oracle encoding. -/
theorem popPartialMissing_not_zero (n : Nat) :
    popPartialEval popPartialNowhere .oracle n ≠ popPartialEval popPartialZero .oracle n := by
  simp [popPartialEval, popPartialNowhere, popPartialZero]

/-- Forward simulation can hold vacuously while the replacement invents results.
This is exactly why popPartialRealizes requires whole partial equality. -/
theorem popPartialForward_control :
    (∀ n r, r ∈ popPartialNowhere n → r ∈ popPartialEval popPartialNowhere .zero n) ∧
    ¬ popPartialRealizes popPartialNowhere popPartialNowhere .zero := by
  constructor
  · intro n r hr
    simp [popPartialNowhere] at hr
  · intro h
    have hh := h 0
    simp [popPartialEval, popPartialNowhere] at hh

def popPartialEcho : popCode := .comp .left (.pair .oracle .oracle)

theorem popPartialEcho_run (O : Nat →. Nat) (n r : Nat) (hr : r ∈ O n) :
    popPartialExec O popPartialEcho n r 3 [(n, r), (n, r)] := by
  simpa [popPartialEcho, Nat.unpair_pair] using popPartialExec.comp
    (popPartialExec.pair (popPartialExec.oracle hr) (popPartialExec.oracle hr))
    (popPartialExec.left (O := O) (Nat.pair r r))

theorem popPartialEcho_correct (O : Nat →. Nat) :
    popPartialRealizes O O popPartialEcho := by
  intro n
  apply Part.ext
  intro r
  constructor
  · intro h
    obtain ⟨p, hp, hr⟩ := (popPartialEval_comp_mem O .left (.pair .oracle .oracle) n r).mp h
    change p ∈ (Nat.pair <$> O n <*> O n) at hp
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    have he : r = a := by simpa [popPartialEval, Nat.unpair_pair] using hr
    exact he.symm ▸ ha
  · intro hr
    exact popPartialExec_sound (popPartialEcho_run O n r hr)

/-- This bound is proved from the actual echo code's execution rules. -/
theorem popPartialEcho_bill {O : Nat →. Nat} {n r w : Nat} {qs : List (Nat × Nat)}
    (h : popPartialExec O popPartialEcho n r w qs) : popPartialBill (fun _ => 1) w qs = 5 := by
  cases h with
  | comp hp hl =>
    cases hp with
    | pair ha hb =>
      cases ha with
      | oracle ha =>
        cases hb with
        | oracle hb =>
          cases hl
          rfl

theorem popPartialSum_const (c : Nat) (as : List (Nat × Nat)) :
    (as.map (fun _ => c)).sum = c * as.length := by
  induction as with
  | nil => simp
  | cons _ as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem popPartialEcho_budget {O : Nat →. Nat} {e : popCode} {n r w : Nat}
    {as : List (Nat × Nat)} (h : popPartialExec O e n r w as) : ∃ v ts,
    popPartialExec O (popSubst popPartialEcho e) n r (w + v) ts ∧
      popPartialBill (fun _ => 1) (w + v) ts ≤ w + 5 * as.length := by
  obtain ⟨v, ts, hr, hb⟩ := popPartialSubst_budget popPartialEcho (popPartialEcho_correct O)
    (fun _ => 1) (fun _ => 5) (fun _ _ _ _ hq => le_of_eq (popPartialEcho_bill hq)) h
  exact ⟨v, ts, hr, by simpa only [popPartialSum_const] using hb⟩

theorem popPartialEcho_service (O : Nat →. Nat) (as : List (Nat × Nat))
    (ha : popPartialAnswers O as) : popPartialService O popPartialEcho as
      (3 * as.length) (as.flatMap (fun p => [p, p])) := by
  revert ha
  induction as with
  | nil => intro _; exact .nil
  | cons p as ih =>
    intro ha
    rcases p with ⟨a, r⟩
    have hr := popPartialEcho_run O a r (ha (a, r) (by simp))
    have ht := ih (fun p hp => ha p (by simp [hp]))
    simpa [Nat.mul_succ, Nat.add_comm] using popPartialService.cons hr ht

def popPartialEchoTower : Nat → popCode
  | 0 => .oracle
  | k + 1 => popSubst popPartialEcho (popPartialEchoTower k)

theorem popPartialEchoTower_correct (O : Nat →. Nat) (k : Nat) :
    popPartialRealizes O O (popPartialEchoTower k) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    exact popPartialCompose_correct (popPartialEchoTower k) popPartialEcho ih (popPartialEcho_correct O)

theorem popPartialEchoTower_leaves (k : Nat) : popLeaves (popPartialEchoTower k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [popPartialEchoTower, popSubst_leaves, popPartialEcho, popLeaves, ih, pow_succ]

theorem popPartialEchoTower_size (k : Nat) : popSize (popPartialEchoTower k) + 3 = 4 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := popSize_split (popPartialEchoTower k)
    rw [popPartialEchoTower, popSubst_size]
    simp only [popPartialEchoTower_leaves, popPartialEcho, popSize, pow_succ] at *
    omega

theorem popPartialDup_replicate (m : Nat) (p : Nat × Nat) :
    (List.replicate m p).flatMap (fun q => [q, q]) = List.replicate (2 * m) p := by
  induction m <;> simp [List.replicate_succ, Nat.mul_succ, *]

/-- A family of actual successful runs, with no oracle totality assumption. -/
theorem popPartialEchoTower_run (O : Nat →. Nat) (k n r : Nat) (hr : r ∈ O n) :
    popPartialExec O (popPartialEchoTower k) n r (3 * (2 ^ k - 1))
      (List.replicate (2 ^ k) (n, r)) := by
  induction k with
  | zero => simpa [popPartialEchoTower] using popPartialExec.oracle hr
  | succ k ih =>
    change popPartialExec O (popSubst popPartialEcho (popPartialEchoTower k)) n r
      (3 * (2 ^ (k + 1) - 1)) (List.replicate (2 ^ (k + 1)) (n, r))
    have hs := popPartialEcho_service O _ (popPartialExec_answers ih)
    have ht := popPartialSubst_service popPartialEcho ih hs
    have hp : 0 < (2 : Nat) ^ k := pow_pos (by decide) _
    have hc : 3 * (2 ^ k - 1) + 3 * 2 ^ k = 3 * (2 ^ (k + 1) - 1) := by
      rw [pow_succ]
      omega
    have hq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega
    simpa only [List.length_replicate, popPartialDup_replicate, hc, hq] using ht

/-- Inhabited non-Boolean answer 7 and a real hole survive every stage. -/
theorem popPartialHole_benchmark (k : Nat) :
    popPartialExec (popPartialAt 0 7) (popPartialEchoTower k) 0 7
      (3 * (2 ^ k - 1)) (List.replicate (2 ^ k) (0, 7)) ∧
    popPartialEval (popPartialAt 0 7) (popPartialEchoTower k) 1 = Part.none := by
  exact ⟨popPartialEchoTower_run _ k 0 7 (by simp [popPartialAt]),
    (popPartialEchoTower_correct (popPartialAt 0 7) k 1).trans (by simp [popPartialAt])⟩

end TreeCalculus.Bridge
