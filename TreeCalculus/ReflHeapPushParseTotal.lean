/-
# Total elementary reader work, including malformed input

A rank observes the remaining wire and actual decoded-row accumulator.
Each real reader transition strictly decreases it. Starting on raw xs the
rank is 4*xs.length+4, so termination/work/allocation and chronological peak
hold for EVERY token list, whether it parses or fails. Rank/length are proof
observations only; the executable next function does not compute them.

Not proved here: external byte/alphabet layout construction, complete raw
evaluator failures or host runtime.
-/
import TreeCalculus.ReflHeapPushParse

namespace TreeCalculus
namespace Tree

def rhpParseResume_rows : rhpParseResume → Nat
  | .capacity => 0
  | .root _ => 0
  | .stem _ _ _ acc => acc.length
  | .forkLeft _ _ _ acc => acc.length
  | .forkRight _ _ _ acc _ => acc.length

def rhpParseRank : rhpParseCfg → Nat
  | .start xs => 4 * xs.length + 4
  | .unary xs _ resume => 4 * xs.length + 2 * rhpParseResume_rows resume + 3
  | .cells _ _ _ xs acc => 4 * xs.length + 2 * acc.length + 3
  | .reverse H _ _ _ => H.length + 1
  | .done _ _ _ => 0
  | .failed => 0

def rhpParseTerminal : rhpParseCfg → Prop
  | .done _ _ _ => True
  | .failed => True
  | _ => False

theorem rhpParse_rank_decreases {c d : rhpParseCfg} {label : Fin 9}
    (h : rhpParseNext c = some (label, d)) : rhpParseRank d < rhpParseRank c := by
  cases c with
  | start xs => cases h; simp only [rhpParseRank, rhpParseResume_rows]; omega
  | unary xs out resume =>
    cases xs with
    | nil => cases h; simp only [rhpParseRank, List.length_nil]; omega
    | cons x xs =>
      cases x with
      | zero =>
        cases resume <;> cases h <;>
          simp only [rhpParseRank, rhpParseResume_rows, List.length_cons, List.length_nil] <;> omega
      | one =>
        cases h
        simp only [rhpParseRank, List.length_cons]
        omega
      | leafTag => cases h; simp only [rhpParseRank, List.length_cons]; omega
      | stemTag => cases h; simp only [rhpParseRank, List.length_cons]; omega
      | forkTag => cases h; simp only [rhpParseRank, List.length_cons]; omega
  | cells remaining capacity r xs acc =>
    cases remaining with
    | nil =>
      cases xs with
      | nil => cases h; simp only [rhpParseRank, List.length_nil]; omega
      | cons x xs => cases h; simp only [rhpParseRank, List.length_cons]; omega
    | cons _ remaining =>
      cases xs with
      | nil => cases h; simp only [rhpParseRank, List.length_nil]; omega
      | cons x xs =>
        cases x <;> cases h <;>
          simp only [rhpParseRank, rhpParseResume_rows, List.length_cons] <;> omega
  | reverse H out capacity r =>
    cases H <;> cases h <;> simp only [rhpParseRank, List.length_nil, List.length_cons] <;> omega
  | done H capacity r => simp only [rhpParseNext, reduceCtorEq] at h
  | failed => simp only [rhpParseNext, reduceCtorEq] at h

theorem rhpParse_none_terminal {c : rhpParseCfg} (h : rhpParseNext c = none) :
    rhpParseTerminal c := by
  cases c with
  | start xs => simp [rhpParseNext] at h
  | unary xs out resume =>
    cases xs with
    | nil => simp [rhpParseNext] at h
    | cons x xs => cases x <;> simp [rhpParseNext] at h
  | cells remaining capacity r xs acc =>
    cases remaining with
    | nil => cases xs <;> simp [rhpParseNext] at h
    | cons _ remaining =>
      cases xs with
      | nil => simp [rhpParseNext] at h
      | cons x xs => cases x <;> simp [rhpParseNext] at h
  | reverse H out capacity r => cases H <;> simp [rhpParseNext] at h
  | done H capacity r => trivial
  | failed => trivial

/-- No machine adequacy/termination assumption is used: well-founded
induction consumes the actual executable next equation at each step. -/
theorem rhpParse_total (c : rhpParseCfg) :
    ∃ d steps allocated, rhpParseExec c steps allocated d ∧
      rhpParseTerminal d ∧ steps ≤ rhpParseRank c := by
  have main : ∀ n c, rhpParseRank c = n →
      ∃ d steps allocated, rhpParseExec c steps allocated d ∧
        rhpParseTerminal d ∧ steps ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      cases hn : rhpParseNext c with
      | none => exact ⟨c, 0, 0, .refl c, rhpParse_none_terminal hn, Nat.zero_le _⟩
      | some q =>
        obtain ⟨label, d⟩ := q
        have hdec : rhpParseRank d < n := by
          have hdec := rhpParse_rank_decreases hn
          omega
        obtain ⟨e, t, a, hpath, hterminal, hbound⟩ := ih (rhpParseRank d) hdec d rfl
        have hs : rhpParseStep c label.val d := by
          simp only [rhpParseStep, hn, Option.map_some]
        exact ⟨e, t + 1, label.val + a, .cons hs hpath, hterminal, by omega⟩
  exact main (rhpParseRank c) c rfl

/-- Linear total reader work from a supplied raw wire layout. Failed and
successful paths both retain every allocation and exact deterministic run. -/
theorem rhpParse_raw_resources (xs : List r15HeapWire) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpParseExec (.start xs) steps allocated d ∧ rhpParseTerminal d ∧
      rhpParseRunFor steps (.start xs) = (allocated, d) ∧
      steps ≤ 4 * xs.length + 4 ∧ allocated ≤ 8 * (4 * xs.length + 4) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpParseInitial xs) es ∧
      r15HeapTrace_peak (rhpParseInitial xs) es = rhpParseInitial xs + allocated := by
  obtain ⟨d, steps, allocated, hp, hterm, hb⟩ := rhpParse_total (.start xs)
  have hs : steps ≤ 4 * xs.length + 4 := hb
  have ha := Nat.le_trans (rhpParseExec_allocation hp) (Nat.mul_le_mul_left 8 hs)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpParseExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpParseInitial xs)
  exact ⟨d, steps, allocated, es, hp, hterm, rhpParseExec_runFor hp, hs, ha,
    hn, hsum, hv, hpeak⟩

end Tree
end TreeCalculus
