/-
# Actual interpreter clocks and executable identity padding

All existing structurally clocked qtm14 source programs have odd internal
times. The actual global identity and its signed reversal take 7 and 9
internal ticks. Appending them costs 10 and 12 ticks. These two executable
identities constructively align arbitrary odd clocks at max+50.

Not proved here. These are interpreter control times, not schedule ticks.
No full-state machine cleanup or computable complete-register bound follows
from clock alignment alone. The unmodified register tree translation is
shown NOT to have the old equal-three-arm clock certificate.
-/
import TreeCalculusMathlib.QTreeSyncPushTree
import TreeCalculusMathlib.QTreeMachineClock

namespace TreeCalculus
namespace Gat

mutual
theorem qspMachineClock_odd {p : qto14Prog} {t : Nat} (h : qtm14Clock p t) : t % 2 = 1 := by
  cases h with
  | forward hb => exact qspMachineBodyClock_odd hb
  | backward hb => have hh := qspMachineBodyClock_odd hb; omega
theorem qspMachineBodyClock_odd {p : qto14Body} {t : Nat} (h : qtm14BodyClock p t) : t % 2 = 1 := by
  cases h with
  | stem => rfl
  | push u => rfl
  | root => rfl
  | phase => rfl
  | rot hp => have hh := qspMachineClock_odd hp; omega
  | seq hp hq =>
    have ha := qspMachineClock_odd hp
    have hb := qspMachineClock_odd hq
    omega
  | tri hp hq hr => have hh := qspMachineClock_odd hp; omega
end

theorem qspMachineId_clock : qtm14Clock qto14IdProg 7 :=
  .forward (.seq (.forward .stem) (.backward .stem))

theorem qspMachineIdReverse_clock : qtm14Clock (qto14SyntaxReverse qto14IdProg) 9 :=
  .backward (.seq (.forward .stem) (.backward .stem))

theorem qspMachineIdReverse_denote :
    qto14Denote (qto14SyntaxReverse qto14IdProg) = qto14Identity Tree := by
  rw [qto14Denote_reverse, qto14IdProg_denote, qto14Identity_dagger]

def qspPadTen (p : qto14Prog) : Nat → qto14Prog
  | 0 => p
  | k + 1 => qto14SeqProg (qspPadTen p k) qto14IdProg

def qspPadTwelve (p : qto14Prog) : Nat → qto14Prog
  | 0 => p
  | k + 1 => qto14SeqProg (qspPadTwelve p k) (qto14SyntaxReverse qto14IdProg)

theorem qspPadTen_clock (p : qto14Prog) (t k : Nat) (h : qtm14Clock p t) :
    qtm14Clock (qspPadTen p k) (t + 10 * k) := by
  induction k with
  | zero => simpa [qspPadTen] using h
  | succ k ih =>
    simpa [qspPadTen, qto14SeqProg, Nat.mul_succ, Nat.add_assoc] using
      qtm14Clock.forward (qtm14BodyClock.seq ih qspMachineId_clock)

theorem qspPadTwelve_clock (p : qto14Prog) (t k : Nat) (h : qtm14Clock p t) :
    qtm14Clock (qspPadTwelve p k) (t + 12 * k) := by
  induction k with
  | zero => simpa [qspPadTwelve] using h
  | succ k ih =>
    simpa [qspPadTwelve, qto14SeqProg, Nat.mul_succ, Nat.add_assoc] using
      qtm14Clock.forward (qtm14BodyClock.seq ih qspMachineIdReverse_clock)

theorem qspPadTen_denote (p : qto14Prog) (k : Nat) :
    qto14Denote (qspPadTen p k) = qto14Denote p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply qto14Action_injective
    simp [qspPadTen, qto14Denote_seq, qto14Action_comp, ih,
      qto14IdProg_denote, qto14Identity_action]
    rfl

theorem qspPadTwelve_denote (p : qto14Prog) (k : Nat) :
    qto14Denote (qspPadTwelve p k) = qto14Denote p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply qto14Action_injective
    simp [qspPadTwelve, qto14Denote_seq, qto14Action_comp, ih,
      qspMachineIdReverse_denote, qto14Identity_action]
    rfl

def qspPadCounts (t T : Nat) : Nat × Nat :=
  (((T - t) / 2) / 5 - ((T - t) / 2) % 5, ((T - t) / 2) % 5)

theorem qspPadCounts_exact (t T : Nat) (hgap : t + 50 ≤ T) (hpar : t % 2 = T % 2) :
    t + 10 * (qspPadCounts t T).1 + 12 * (qspPadCounts t T).2 = T := by
  simp only [qspPadCounts]
  omega

def qspPadTo (p : qto14Prog) (t T : Nat) : qto14Prog :=
  qspPadTwelve (qspPadTen p (qspPadCounts t T).1) (qspPadCounts t T).2

theorem qspPadTo_denote (p : qto14Prog) (t T : Nat) :
    qto14Denote (qspPadTo p t T) = qto14Denote p := by
  rw [qspPadTo, qspPadTwelve_denote, qspPadTen_denote]

theorem qspPadTo_clock (p : qto14Prog) (t T : Nat) (h : qtm14Clock p t)
    (hgap : t + 50 ≤ T) (hpar : t % 2 = T % 2) : qtm14Clock (qspPadTo p t T) T := by
  have hp := qspPadTwelve_clock (qspPadTen p (qspPadCounts t T).1)
    (t + 10 * (qspPadCounts t T).1) (qspPadCounts t T).2
    (qspPadTen_clock p t (qspPadCounts t T).1 h)
  simpa only [qspPadTo, qspPadCounts_exact t T hgap hpar] using hp

def qspCommonTime (a b c : Nat) : Nat := max (max a b) c + 50

theorem qspCommonTime_odd (a b c : Nat) (ha : a % 2 = 1)
    (hb : b % 2 = 1) (hc : c % 2 = 1) : qspCommonTime a b c % 2 = 1 := by
  simp only [qspCommonTime]
  omega

theorem qspCommonTime_gaps (a b c : Nat) :
    a + 50 ≤ qspCommonTime a b c ∧ b + 50 ≤ qspCommonTime a b c ∧
      c + 50 ≤ qspCommonTime a b c := by
  simp only [qspCommonTime]
  omega

theorem qspMachineId_clock_unique {t : Nat} (h : qtm14Clock qto14IdProg t) : t = 7 := by
  cases h with
  | forward hb =>
    cases hb with
    | seq ha hb =>
      cases ha with
      | forward ha =>
        cases ha
        cases hb with
        | backward hb => cases hb; rfl

theorem qspMachineFlipOn_clock_lower (p : qto14Prog) {t : Nat}
    (h : qtm14Clock (qto14FlipOnProg p) t) : 12 ≤ t := by
  cases h with
  | forward hb =>
    cases hb with
    | seq hp hr =>
      cases hp with
      | forward hp =>
        cases hp
        cases hr with
        | forward hr =>
          cases hr with
          | rot hs =>
            cases hs with
            | forward hs =>
              cases hs with
              | seq hpop ha =>
                cases hpop with
                | backward hpop => cases hpop; omega

theorem qspMachineSecond_clock_lower (p : qto14Prog) {t : Nat}
    (h : qtm14Clock (qspSecondSource p) t) : 27 ≤ t := by
  cases h with
  | forward hb =>
    cases hb with
    | seq ha hb =>
      have h1 := qspMachineFlipOn_clock_lower qto14IdProg ha
      have h2 := qspMachineFlipOn_clock_lower p hb
      omega

/-- A precise obstruction to applying the old clock theorem without retiming.
Its certificate demands all THREE arms, including the unused malformed-bit arm. -/
theorem qspUnretimed_branch_no_clock {n : Nat} (p q : qspSource n) :
    ¬ ∃ t, qtm14Clock (qspTreeSource (.branch p q)) t := by
  rintro ⟨t, h⟩
  cases h with
  | forward hb =>
    cases hb with
    | tri h0 h1 h2 =>
      have hsmall := qspMachineId_clock_unique h0
      have hlarge := qspMachineSecond_clock_lower (qspTreeSource q) h1
      omega

end Gat
end TreeCalculus
