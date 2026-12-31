/-
# Finite proof search for the frozen-box extension

`gbsSearch` runs the new total checker on the finite height-bounded list
`gpwAll k`, discarding proofs whose exact size exceeds k. **`gbsSearch_iff`**
proves that the boolean answer is true exactly for `gbsPrv k s`.
**`gbsPrv_iff_checked`** gives a certificate-only statement: there is a tree
t of size at most k that the executable checker accepts at cost exactly
its own size. **`gbsSearch_old`** preserves every successful S₁ search at
the same budget, and **`gbsSearch_collapse`** preserves an original S₂
search at the explicitly increased linear budget.

Not proved here. These are executable Lean functions and kernel theorems,
not compiled tree programs. No evaluation-time bound or bots using the
new search tree are asserted.
-/
import TreeCalculus.GatBoundConFullRefl

namespace TreeCalculus
namespace Gat

/-- Acceptance of a certificate within the given budget. -/
def gbsAccept (k : Nat) (s t : Tree) : Bool :=
  match gbsChk t with
  | some (s', c) => decide (s' = s) && decide (c ≤ k)
  | none => false

/-- A finite, executable bounded search for extension proofs. -/
def gbsSearch (k : Nat) (s : Tree) : Bool := (gpwAll k).any (gbsAccept k s)

/-- **Bounded provability has exactly the advertised checked tree certificates.** -/
theorem gbsPrv_iff_checked (k : Nat) (s : Tree) :
    gbsPrv k s ↔ ∃ t, gbsChk t = some (s, t.size) ∧ t.size ≤ k := by
  constructor
  · rintro ⟨t, c, h, hc⟩
    have he := gbsR_size h
    subst c
    exact ⟨t, gbsChk_of_R h, hc⟩
  · rintro ⟨t, h, hc⟩
    exact ⟨t, t.size, gbsR_of_chk _ _ _ h, hc⟩

/-- **Bounded search is correct and complete.** -/
theorem gbsSearch_iff {k : Nat} {s : Tree} : gbsSearch k s = true ↔ gbsPrv k s := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.any_eq_true.1 h
    cases hc : gbsChk t with
    | none => simp [gbsAccept, hc] at ht
    | some p =>
      obtain ⟨s', c⟩ := p
      simp only [gbsAccept, hc, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, hk⟩ := ht
      exact ⟨t, c, gbsR_of_chk _ _ _ hc, hk⟩
  · rintro ⟨t, c, h, hc⟩
    apply List.any_eq_true.2
    refine ⟨t, gbsPrv_finite h hc, ?_⟩
    simp [gbsAccept, gbsChk_of_R h, hc]

/-- **Every old successful bounded search remains successful at the same budget.** -/
theorem gbsSearch_old {k : Nat} {s : Tree} (h : gpwSearch gpbAx k s = true) :
    gbsSearch k s = true :=
  gbsSearch_iff.2 (gbsInclude (gpwSearch_iff.1 h))

/-- **The old S₂ search embeds with the proved linear budget overhead.** -/
theorem gbsSearch_collapse {K k : Nat} {s : Tree}
    (h : gpwSearch gpbAx k (gpwImp (gpbCon K) s) = true) :
    gbsSearch (k + 8514 * K + 39051) s = true :=
  gbsSearch_iff.2 (gbsCollapse_linear (gpwSearch_iff.1 h))

end Gat
end TreeCalculus
