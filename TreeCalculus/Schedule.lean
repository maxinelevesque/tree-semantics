/-
# Scheduling on `p` cores: Brent's bound for cost graphs

An evaluation's cost is a series-parallel graph of unit steps: some steps
must follow others, some may run side by side. This module proves, for any
such graph, the bounds a scheduler needs.

* `SP`, `SP.work`, `SP.span`, `SP.pars`   graphs, their total work, their critical path,
                                     and their number of parallel forks
* `SP.span_le_work`, `SP.work_le_pars`   span ≤ work ≤ (forks + 1) × span
* `SP.ready`, `SP.round`             the steps ready to run, and one round of a greedy
                                     scheduler that runs as many of them as it has cores
* `SP.greedy`                        the number of rounds a greedy scheduler takes
* `SP.brent`                         **Brent's bound**: with `p + 1` cores,
                                     `(p + 1) · rounds ≤ work + (p + 1) · span`
* `SP.span_le_greedy`, `SP.work_le_greedy`   and no fewer rounds than the span or than
                                     `work / (p + 1)`: greedy is within a factor of two of
                                     the larger of the two lower bounds
-/
import TreeCalculus.Relevance

namespace TreeCalculus

/-- Series-parallel graphs of unit steps. -/
inductive SP where
  | nil : SP
  | step : SP
  | seq : SP → SP → SP
  | par : SP → SP → SP

namespace SP

/-- Total number of steps. -/
def work : SP → Nat
  | nil => 0
  | step => 1
  | seq a b => work a + work b
  | par a b => work a + work b

/-- Length of the longest chain of steps that must run one after another. -/
def span : SP → Nat
  | nil => 0
  | step => 1
  | seq a b => span a + span b
  | par a b => max (span a) (span b)

/-- Number of parallel forks. -/
def pars : SP → Nat
  | nil => 0
  | step => 0
  | seq a b => pars a + pars b
  | par a b => pars a + pars b + 1

theorem span_le_work : ∀ g : SP, span g ≤ work g
  | nil => Nat.le_refl _
  | step => Nat.le_refl _
  | seq a b => by have := span_le_work a; have := span_le_work b; simp only [span, work]; omega
  | par a b => by have := span_le_work a; have := span_le_work b; simp only [span, work]; omega

theorem span_eq_zero : ∀ g : SP, span g = 0 ↔ work g = 0
  | nil => by simp [span, work]
  | step => by simp [span, work]
  | seq a b => by
    have := span_eq_zero a; have := span_eq_zero b; simp only [span, work]; omega
  | par a b => by
    have := span_eq_zero a; have := span_eq_zero b; simp only [span, work]; omega

/-- **Work is at most forks plus one, times span.** -/
theorem work_le_pars : ∀ g : SP, work g ≤ (pars g + 1) * span g
  | nil => by simp [work]
  | step => by simp [work, span, pars]
  | seq a b => by
    have ha := work_le_pars a
    have hb := work_le_pars b
    simp only [work, span, pars]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at ha hb ⊢
    omega
  | par a b => by
    have ha := work_le_pars a
    have hb := work_le_pars b
    have m1 : pars a * span a ≤ pars a * max (span a) (span b) :=
      Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
    have m2 : pars b * span b ≤ pars b * max (span a) (span b) :=
      Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
    have l1 := Nat.le_max_left (span a) (span b)
    have l2 := Nat.le_max_right (span a) (span b)
    simp only [work, span, pars]
    simp only [Nat.add_mul, Nat.one_mul] at ha hb ⊢
    omega

/-! ## Greedy scheduling -/

/-- Steps ready to run: those whose predecessors have all run. -/
def ready : SP → Nat
  | nil => 0
  | step => 1
  | seq a b => if work a = 0 then ready b else ready a
  | par a b => ready a + ready b

/-- One round with `p` cores: run `min p (ready g)` ready steps, leftmost first. -/
def round : Nat → SP → SP
  | _, nil => nil
  | p, step => if p = 0 then step else nil
  | p, seq a b => if work a = 0 then seq a (round p b) else seq (round p a) b
  | p, par a b => par (round p a) (round (p - min p (ready a)) b)

theorem ready_pos : ∀ g : SP, 0 < work g → 0 < ready g
  | nil, h => by simp [work] at h
  | step, _ => by simp [ready]
  | seq a b, h => by
    simp only [work] at h
    simp only [ready]
    split
    · exact ready_pos b (by omega)
    · exact ready_pos a (by omega)
  | par a b, h => by
    simp only [work] at h
    simp only [ready]
    rcases Nat.eq_zero_or_pos (work a) with ha | ha
    · have := ready_pos b (by omega); omega
    · have := ready_pos a ha; omega

/-- **A round runs exactly `min p (ready g)` steps.** -/
theorem work_round : ∀ (p : Nat) (g : SP), work (round p g) + min p (ready g) = work g
  | _, nil => by simp [round, work, ready]
  | p, step => by
    simp only [round, work, ready]
    split <;> simp [work] <;> omega
  | p, seq a b => by
    simp only [round, ready]
    split
    · have := work_round p b; simp only [work]; omega
    · have := work_round p a; simp only [work]; omega
  | p, par a b => by
    have ha := work_round p a
    have hb := work_round (p - min p (ready a)) b
    simp only [round, work, ready]
    omega

theorem span_round_le : ∀ (p : Nat) (g : SP), span (round p g) ≤ span g
  | _, nil => by simp [round, span]
  | p, step => by simp only [round]; split <;> simp [span]
  | p, seq a b => by
    simp only [round]
    split
    · have := span_round_le p b; simp only [span]; omega
    · have := span_round_le p a; simp only [span]; omega
  | p, par a b => by
    have := span_round_le p a
    have := span_round_le (p - min p (ready a)) b
    simp only [round, span]
    omega

/-- **A round that runs every ready step shortens the critical path.** -/
theorem span_round_lt : ∀ (p : Nat) (g : SP), ready g ≤ p → 0 < work g →
    span (round p g) + 1 ≤ span g
  | _, nil, _, h => by simp [work] at h
  | p, step, hr, _ => by
    simp only [ready] at hr
    simp only [round, span, ite_eq_right (show ¬ p = 0 by omega)]
    omega
  | p, seq a b, hr, h => by
    simp only [work] at h
    simp only [ready] at hr
    simp only [round]
    split
    · rename_i ha
      rw [ite_eq_left ha] at hr
      have := span_round_lt p b hr (by omega)
      have := (span_eq_zero a).mpr ha
      simp only [span]; omega
    · rename_i ha
      rw [ite_eq_right ha] at hr
      have := span_round_lt p a hr (by omega)
      simp only [span]; omega
  | p, par a b, hr, h => by
    simp only [work] at h
    simp only [ready] at hr
    have sa : (work a = 0 ∧ span a = 0 ∧ span (round p a) = 0) ∨
        span (round p a) + 1 ≤ span a := by
      rcases Nat.eq_zero_or_pos (work a) with hx | hx
      · have h0 := (span_eq_zero a).mpr hx
        have := span_round_le p a
        exact .inl ⟨hx, h0, by omega⟩
      · exact .inr (span_round_lt p a (by omega) hx)
    have sb : (work b = 0 ∧ span b = 0 ∧ span (round (p - min p (ready a)) b) = 0) ∨
        span (round (p - min p (ready a)) b) + 1 ≤ span b := by
      rcases Nat.eq_zero_or_pos (work b) with hx | hx
      · have h0 := (span_eq_zero b).mpr hx
        have := span_round_le (p - min p (ready a)) b
        exact .inl ⟨hx, h0, by omega⟩
      · exact .inr (span_round_lt _ b (by omega) hx)
    simp only [round, span]
    omega

/-- A round never shortens the critical path by more than one. -/
theorem span_le_round_succ : ∀ (p : Nat) (g : SP), span g ≤ span (round p g) + 1
  | _, nil => by simp [round, span]
  | p, step => by simp only [round]; split <;> simp [span]
  | p, seq a b => by
    simp only [round]
    split
    · rename_i ha
      have := span_le_round_succ p b
      have := (span_eq_zero a).mpr ha
      simp only [span]; omega
    · have := span_le_round_succ p a; simp only [span]; omega
  | p, par a b => by
    have := span_le_round_succ p a
    have := span_le_round_succ (p - min p (ready a)) b
    simp only [round, span]
    omega

theorem work_round_lt (p : Nat) (g : SP) (h : work g ≠ 0) : work (round (p + 1) g) < work g := by
  have := work_round (p + 1) g
  have := ready_pos g (by omega)
  omega

/-- The number of rounds a greedy scheduler with `p + 1` cores takes. -/
def greedy (p : Nat) (g : SP) : Nat :=
  if h : work g = 0 then 0 else greedy p (round (p + 1) g) + 1
termination_by work g
decreasing_by exact work_round_lt p g h

/-- **Brent's bound.** A greedy scheduler with `p + 1` cores finishes in at
most `work / (p + 1) + span` rounds. -/
theorem brent (p : Nat) (g : SP) : (p + 1) * greedy p g ≤ work g + (p + 1) * span g := by
  rw [greedy]
  split
  · simp
  · rename_i h
    have ih := brent p (round (p + 1) g)
    have hw := work_round (p + 1) g
    rw [Nat.mul_succ]
    rcases Nat.lt_or_ge (ready g) (p + 1) with hr | hr
    · -- every ready step ran: the critical path got shorter
      have hs := span_round_lt (p + 1) g (by omega) (by omega)
      have := Nat.mul_le_mul_left (p + 1) hs
      rw [Nat.mul_succ] at this
      omega
    · -- every core was busy
      have hs := Nat.mul_le_mul_left (p + 1) (span_round_le (p + 1) g)
      omega
termination_by work g
decreasing_by all_goals exact work_round_lt p g (by assumption)

/-- **No fewer rounds than the span.** -/
theorem span_le_greedy (p : Nat) (g : SP) : span g ≤ greedy p g := by
  rw [greedy]
  split
  · rename_i h; exact Nat.le_of_eq ((span_eq_zero g).mpr h)
  · rename_i h
    have ih := span_le_greedy p (round (p + 1) g)
    have := span_le_round_succ (p + 1) g
    omega
termination_by work g
decreasing_by all_goals exact work_round_lt p g (by assumption)

/-- **No fewer rounds than `work / (p + 1)`.** -/
theorem work_le_greedy (p : Nat) (g : SP) : work g ≤ (p + 1) * greedy p g := by
  rw [greedy]
  split
  · rename_i h; omega
  · rename_i h
    have ih := work_le_greedy p (round (p + 1) g)
    have := work_round (p + 1) g
    have : min (p + 1) (ready g) ≤ p + 1 := Nat.min_le_left _ _
    rw [Nat.mul_succ]
    omega
termination_by work g
decreasing_by all_goals exact work_round_lt p g (by assumption)

theorem greedy_zero_le (g : SP) : greedy 0 g ≤ work g := by
  rw [greedy]
  split
  · omega
  · rename_i h
    have ih := greedy_zero_le (round (0 + 1) g)
    have hw := work_round (0 + 1) g
    have hr := ready_pos g (by omega)
    omega
termination_by work g
decreasing_by all_goals exact work_round_lt 0 g (by assumption)

/-- With one core, greedy scheduling takes exactly the work. -/
theorem greedy_one (g : SP) : greedy 0 g = work g := by
  have h2 := work_le_greedy 0 g
  simp only [Nat.zero_add, Nat.one_mul] at h2
  exact Nat.le_antisymm (greedy_zero_le g) h2

end SP
end TreeCalculus
