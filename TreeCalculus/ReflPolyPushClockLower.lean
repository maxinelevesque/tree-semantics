/-
An operational lower bound for the compiled variable-coefficient clock.
The suffix is part of the measured input. Keeping it as long as the
coefficient also forces new depth in the degree-one case.
-/
import TreeCalculus.ReflPolyPushClockPeak
import TreeCalculus.GatCostSim

namespace TreeCalculus.Tree
set_option autoImplicit false
set_option maxHeartbeats 2000000

def rppDepth : Tree → Nat
  | .leaf => 1
  | .stem u => rppDepth u + 1
  | .fork u v => max (rppDepth u) (rppDepth v) + 1

theorem rppDepth_eval {P I O : Tree} {t : Nat} (h : EvalC P I O t) :
    rppDepth O ≤ max (rppDepth P) (rppDepth I) + t := by
  induction h <;> simp only [rppDepth] at * <;> omega

private theorem num_depth (n : Nat) : rppDepth (num n) = n + 1 := by
  induction n <;> simp_all [num, rppDepth]

private theorem stems_depth (n : Nat) (s : Tree) :
    rppDepth (rptStems n s) = rppDepth s + n ∧
    (rptStems n s).size = s.size + n := by
  induction n <;> simp_all [rptStems, size, rppDepth, Nat.add_assoc]

def rppClockTree (d : Nat) := fxEntry (rptProg (rpu14ClockDefs d)) (rpu14ClockEntry d)
def rppClockInput (C : Nat) := fork (fork leaf (num C)) (num C)
def rppClockOutput (d C : Nat) := rptStems (C * (C+3)^d) (num C)

theorem rppClock_run (d C : Nat) :
    ∃ t, EvalC (rppClockTree d) (rppClockInput C) (rppClockOutput d C) t := by
  have h := rpu14Clock_spec d leaf C (num C)
  rw [show (fork leaf (num C)).size = C+3 by simp [size, size_num]; omega] at h
  obtain ⟨_, _, run⟩ := gcRunC_of_run h
  cases run with
  | call arg hf body =>
    cases arg with
    | var he =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst_vars
      exact ⟨_, Gat.gcEntry_sim hf body⟩

/-- No constant times the d-th power of the entire input size bounds
either the actual EvalC count or the serialized output on all inputs. -/
theorem rppClock_lower (d B : Nat) :
    ∃ C t, EvalC (rppClockTree d) (rppClockInput C) (rppClockOutput d C) t ∧
      B * (rppClockInput C).size ^ d < t ∧
      B * (rppClockInput C).size ^ d < (rppClockOutput d C).size := by
  let C := B * 3^d + rppDepth (rppClockTree d) + 4
  obtain ⟨t, h⟩ := rppClock_run d C
  refine ⟨C, t, h, ?_⟩
  have hi : (rppClockInput C).size ≤ 3 * (C + 3) := by
    simp only [rppClockInput, size, size_num]
    omega
  have up := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hi d)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at up
  have big : B * 3^d + 4 ≤ C := by unfold C; omega
  have low := Nat.mul_le_mul_right ((C+3)^d) big
  rw [Nat.add_mul] at low
  have pos : 0 < (C+3)^d := Nat.pow_pos (by omega)
  have hc : rppDepth (rppClockTree d) ≤ C := by unfold C; omega
  have depth := rppDepth_eval h
  rw [rppClockOutput, (stems_depth ..).1, num_depth, rppClockInput, rppDepth,
    rppDepth, rppDepth, num_depth] at depth
  rw [rppClockOutput, (stems_depth ..).2, size_num]
  omega

end TreeCalculus.Tree
