/-
# Total paid benchmark preparation on arbitrary source trees

Each actual boot/shape-inspection/numeral/copy transition decreases a rank.
The fixed coefficient instruction count and source size give a polynomial
bound even when preparation rejects malformed input. No desired evaluation
endpoint or cost is assumed. Rank/size are proof observations, not operations
available to Next.

Not proved here: external token/program layout, arbitrary-program evaluation
failure classification, or host runtime.
-/
import TreeCalculus.ReflHeapPushFuel

namespace TreeCalculus
namespace Tree

def rhpFuelRank : rhpFuelCfg → Nat
  | .boot code coefficient arg =>
      (code.length + coefficient.length + 3) * (arg.size + 3) + code.length + 4
  | .outer coefficient arg => (coefficient.length + 3) * (arg.size + 3) + 3
  | .env coefficient env => (coefficient.length + 3) * (env.size + 3) + 2
  | .tail coefficient n tail => (coefficient.length + 3) * (n.size + tail.size + 3) + 1
  | .scan coefficient n _ => (n.size + 2) * (coefficient.length + 2) + 1
  | .copy coefficient todo _ (.next n) =>
      (n.size + 2) * (coefficient.length + 2) + 1 + todo.length + 1
  | .copy coefficient todo _ .extraOne => todo.length + coefficient.length + 3
  | .copy _ todo _ .extraTwo => todo.length + 1
  | .done _ => 0
  | .failed => 0

def rhpFuelTerminal : rhpFuelCfg → Prop
  | .done _ => True
  | .failed => True
  | _ => False

theorem rhpFuel_rank_decreases {c d : rhpFuelCfg} {label : Fin 9}
    (h : rhpFuelNext c = some (label, d)) : rhpFuelRank d < rhpFuelRank c := by
  cases c with
  | boot code coefficient arg =>
    cases code <;> cases h <;>
      simp only [rhpFuelRank, List.length_nil, List.length_cons, Nat.zero_add,
        Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm] <;> omega
  | outer coefficient arg =>
    cases arg <;> cases h <;>
      simp only [rhpFuelRank, Tree.size, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_comm] <;> omega
  | env coefficient env =>
    cases env <;> cases h <;>
      simp only [rhpFuelRank, Tree.size, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_comm] <;> omega
  | tail coefficient n tail =>
    cases tail <;> cases h <;>
      simp only [rhpFuelRank, Tree.size, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_comm] <;> omega
  | scan coefficient n out =>
    cases n <;> cases h <;>
      simp only [rhpFuelRank, Tree.size, Nat.add_mul, Nat.mul_add,
        Nat.one_mul, Nat.mul_one, Nat.mul_comm] <;> omega
  | copy coefficient todo out resume =>
    cases todo <;> cases resume <;> cases h <;>
      simp only [rhpFuelRank, List.length_nil, List.length_cons, Nat.zero_add,
        Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.mul_comm] <;> omega
  | done fuel => simp only [rhpFuelNext, reduceCtorEq] at h
  | failed => simp only [rhpFuelNext, reduceCtorEq] at h

theorem rhpFuel_none_terminal {c : rhpFuelCfg} (h : rhpFuelNext c = none) : rhpFuelTerminal c := by
  cases c with
  | boot code coefficient arg => cases code <;> simp [rhpFuelNext] at h
  | outer coefficient arg => cases arg <;> simp [rhpFuelNext] at h
  | env coefficient env => cases env <;> simp [rhpFuelNext] at h
  | tail coefficient n tail => cases tail <;> simp [rhpFuelNext] at h
  | scan coefficient n out => cases n <;> simp [rhpFuelNext] at h
  | copy coefficient todo out resume => cases todo <;> simp [rhpFuelNext] at h
  | done fuel => trivial
  | failed => trivial

theorem rhpFuel_total (c : rhpFuelCfg) :
    ∃ d steps allocated, rhpFuelExec c steps allocated d ∧ rhpFuelTerminal d ∧ steps ≤ rhpFuelRank c := by
  have main : ∀ n c, rhpFuelRank c = n →
      ∃ d steps allocated, rhpFuelExec c steps allocated d ∧ rhpFuelTerminal d ∧ steps ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      cases hn : rhpFuelNext c with
      | none => exact ⟨c, 0, 0, .refl c, rhpFuel_none_terminal hn, Nat.zero_le _⟩
      | some q =>
        obtain ⟨label, d⟩ := q
        have hdec : rhpFuelRank d < n := by
          have hdec := rhpFuel_rank_decreases hn
          omega
        obtain ⟨e, t, a, hpath, hterminal, hbound⟩ := ih (rhpFuelRank d) hdec d rfl
        have hs : rhpFuelStep c label.val d := by simp only [rhpFuelStep, hn, Option.map_some]
        exact ⟨e, t + 1, label.val + a, .cons hs hpath, hterminal, by omega⟩
  exact main (rhpFuelRank c) c rfl

def rhpFuelRawBudget (C sourceSize : Nat) : Nat := (C + 3) * (sourceSize + 3) + C + 4

def rhpFuelInitial (code : rhpUnary) (arg : Tree) : Nat := 2 * code.length + 3 * arg.size + 64

theorem rhpFuel_raw_resources (code : rhpUnary) (arg : Tree) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpFuelExec (.boot code [] arg) steps allocated d ∧ rhpFuelTerminal d ∧
      rhpFuelRunFor steps (.boot code [] arg) = (allocated, d) ∧
      steps ≤ rhpFuelRawBudget code.length arg.size ∧ allocated ≤ 8 * rhpFuelRawBudget code.length arg.size ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFuelInitial code arg) es ∧
      r15HeapTrace_peak (rhpFuelInitial code arg) es = rhpFuelInitial code arg + allocated := by
  obtain ⟨d, steps, allocated, hp, hterm, hb⟩ := rhpFuel_total (.boot code [] arg)
  have hs : steps ≤ rhpFuelRawBudget code.length arg.size := by
    simpa only [rhpFuelRank, rhpFuelRawBudget, List.length_nil, Nat.add_zero] using hb
  have ha := Nat.le_trans (rhpFuelExec_allocation hp) (Nat.mul_le_mul_left 8 hs)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpFuelExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpFuelInitial code arg)
  exact ⟨d, steps, allocated, es, hp, hterm, rhpFuelExec_runFor hp, hs, ha, hn, hsum, hv, hpeak⟩

end Tree
end TreeCalculus
