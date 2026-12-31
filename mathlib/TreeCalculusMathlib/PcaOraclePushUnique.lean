/-
Unique work and ordered query traces for successful runs, including
minimization and blocking partial oracles. No termination decision.
-/
import TreeCalculusMathlib.PcaOraclePushPartial

namespace TreeCalculus.Bridge

private theorem popPair_inj {a b c d : Nat} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  simpa using congrArg Nat.unpair h

set_option maxHeartbeats 2000000

theorem popExec_det {O : Nat → Bool} {e : popCode} {n r w r' w' : Nat}
    {qs qs' : List Nat} (h : popExec O e n r w qs)
    (g : popExec O e n r' w' qs') : r = r' ∧ w = w' ∧ qs = qs' := by
  suffices ∀ {m u v ts}, popExec O e m u v ts → n = m →
      r = u ∧ w = v ∧ qs = ts from this g rfl
  clear g
  induction h <;> intro m' u' v' ts' g' he <;> cases g'
  all_goals
    try
      obtain ⟨rfl, eq⟩ := popPair_inj he
  all_goals grind only

theorem popPartialExec_det {O : Nat →. Nat} {e : popCode} {n r w r' w' : Nat}
    {qs qs' : List (Nat × Nat)} (h : popPartialExec O e n r w qs)
    (g : popPartialExec O e n r' w' qs') : r = r' ∧ w = w' ∧ qs = qs' := by
  suffices ∀ {m u v ts}, popPartialExec O e m u v ts → n = m →
      r = u ∧ w = v ∧ qs = ts from this g rfl
  clear g
  induction h <;> intro m' u' v' ts' g' he <;> cases g'
  all_goals
    try
      obtain ⟨rfl, eq⟩ := popPair_inj he
  all_goals grind only [Part.mem_unique]

end TreeCalculus.Bridge
