/-
# Total paid source-layout construction, including malformed token inputs

A rank on actual input cursors and continuation tags decreases on every
transition. Raw input therefore reaches done/failure within 5*length+1 real
steps; all allocation and chronological peak follow from that same path.
Rank/length are proof observations, never executable machine operations.

Not proved here: external byte/token layout or host runtime.
-/
import TreeCalculus.ReflHeapPushSource

namespace TreeCalculus
namespace Tree

def rhpSourceFrame_weight : rhpSourceFrame → Nat
  | .stem => 2
  | .left => 4
  | .right _ => 2

def rhpSourceStack_weight : rhpSourceStack → Nat
  | [] => 0
  | f :: k => rhpSourceFrame_weight f + rhpSourceStack_weight k

def rhpSourceRank : rhpSourceCfg → Nat
  | .read xs k => 5 * xs.length + rhpSourceStack_weight k + 1
  | .returning _ xs k => 5 * xs.length + rhpSourceStack_weight k + 2
  | .done _ => 0
  | .failed _ => 0

def rhpSourceTerminal : rhpSourceCfg → Prop
  | .done _ => True
  | .failed _ => True
  | _ => False

theorem rhpSource_rank_decreases {c d : rhpSourceCfg} {label : Fin 9}
    (h : rhpSourceNext c = some (label, d)) : rhpSourceRank d < rhpSourceRank c := by
  cases c with
  | read xs k =>
    cases xs with
    | nil => cases h; simp only [rhpSourceRank, List.length_nil]; omega
    | cons x xs =>
      cases x <;> cases h <;>
        simp only [rhpSourceRank, rhpSourceStack_weight, rhpSourceFrame_weight, List.length_cons] <;> omega
  | returning t xs k =>
    cases k with
    | nil => cases xs <;> cases h <;> simp only [rhpSourceRank, rhpSourceStack_weight] <;> omega
    | cons frame k =>
      cases frame <;> cases h <;>
        simp only [rhpSourceRank, rhpSourceStack_weight, rhpSourceFrame_weight] <;> omega
  | done t => simp only [rhpSourceNext, reduceCtorEq] at h
  | failed rest => simp only [rhpSourceNext, reduceCtorEq] at h

theorem rhpSource_none_terminal {c : rhpSourceCfg} (h : rhpSourceNext c = none) :
    rhpSourceTerminal c := by
  cases c with
  | read xs k =>
    cases xs with
    | nil => simp [rhpSourceNext] at h
    | cons x xs => cases x <;> simp [rhpSourceNext] at h
  | returning t xs k =>
    cases k with
    | nil => cases xs <;> simp [rhpSourceNext] at h
    | cons frame k => cases frame <;> simp [rhpSourceNext] at h
  | done t => trivial
  | failed rest => trivial

theorem rhpSource_total (c : rhpSourceCfg) :
    ∃ d steps allocated, rhpSourceExec c steps allocated d ∧
      rhpSourceTerminal d ∧ steps ≤ rhpSourceRank c := by
  have main : ∀ n c, rhpSourceRank c = n →
      ∃ d steps allocated, rhpSourceExec c steps allocated d ∧
        rhpSourceTerminal d ∧ steps ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      cases hn : rhpSourceNext c with
      | none => exact ⟨c, 0, 0, .refl c, rhpSource_none_terminal hn, Nat.zero_le _⟩
      | some q =>
        obtain ⟨label, d⟩ := q
        have hdec : rhpSourceRank d < n := by
          have hdec := rhpSource_rank_decreases hn
          omega
        obtain ⟨e, t, a, hpath, hterminal, hbound⟩ := ih (rhpSourceRank d) hdec d rfl
        have hs : rhpSourceStep c label.val d := by
          simp only [rhpSourceStep, hn, Option.map_some]
        exact ⟨e, t + 1, label.val + a, .cons hs hpath, hterminal, by omega⟩
  exact main (rhpSourceRank c) c rfl

def rhpSourceInitial (xs : List rhpSourceToken) : Nat := 2 * xs.length + 64

theorem rhpSource_raw_resources (xs : List rhpSourceToken) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpSourceExec (.read xs []) steps allocated d ∧ rhpSourceTerminal d ∧
      rhpSourceRunFor steps (.read xs []) = (allocated, d) ∧
      steps ≤ 5 * xs.length + 1 ∧ allocated ≤ 8 * (5 * xs.length + 1) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpSourceInitial xs) es ∧
      r15HeapTrace_peak (rhpSourceInitial xs) es = rhpSourceInitial xs + allocated := by
  obtain ⟨d, steps, allocated, hp, hterm, hb⟩ := rhpSource_total (.read xs [])
  have hs : steps ≤ 5 * xs.length + 1 := by simpa only [rhpSourceRank, rhpSourceStack_weight, Nat.add_zero] using hb
  have ha := Nat.le_trans (rhpSourceExec_allocation hp) (Nat.mul_le_mul_left 8 hs)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpSourceExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpSourceInitial xs)
  exact ⟨d, steps, allocated, es, hp, hterm, rhpSourceExec_runFor hp, hs, ha,
    hn, hsum, hv, hpeak⟩

/-- The unfinished fork retains both allocated continuation records and its
already built leaf on the actual failing path. -/
theorem rhpSource_truncated_fork :
    rhpSourceExec (.read [.fork, .leaf] []) 4 17 (.failed []) := by
  have h₁ : rhpSourceStep (.read [.fork, .leaf] []) 8 (.read [.leaf] [.left]) := rfl
  have h₂ : rhpSourceStep (.read [.leaf] [.left]) 1 (.returning .leaf [] [.left]) := rfl
  have h₃ : rhpSourceStep (.returning .leaf [] [.left]) 8 (.read [] [.right .leaf]) := rfl
  have h₄ : rhpSourceStep (.read [] [.right .leaf]) 0 (.failed []) := rfl
  exact .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.refl _))))

end Tree
end TreeCalculus
