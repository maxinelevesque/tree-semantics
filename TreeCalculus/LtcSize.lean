/-
# Exact resource accounting for linear tree calculus V5

**`Step.ledger`** says that a contextual step burns exactly three nodes:
`size before + copied = size after + dropped + 3`. Only K drops, only W
copies, and their volumes are the size of the relevant argument.
**`Run.ledger`** sums this over counted runs; **`Run.size_law`** is the
integer equation `copied - dropped = 3 * steps + size end - size start`.
**`Run.linear_steps`** fixes the length of every copy-free, drop-free run
from its endpoint sizes; **`Run.linear_length`** compares two such runs.
`RestrictedRun` also states these conclusions using explicit bans on K/W.

The [disp] rules and size-law claim come from `disp-ic.md` §3.1, disp
commit `26e2509`. Compare `Tree.Rev.EvalT.ledger` in `Reversible.lean`:
that tree-calculus ledger has a rule-dependent burn of 2–4 nodes; LTC has
the uniform burn 3. The comparison is prose, without importing that module.

Not proved here. A compiler producing K/W-free runs, essential-copy
optimality, bounds on all reduction strategies, and interaction-net costs
are outside this term-rewriting ledger. K/W-free refers to the actual
fired rules, not a syntactic occurrence test on the initial term.
-/
import TreeCalculus.LtcCore

namespace TreeCalculus.Ltc
open _root_.TreeCalculus.Ltc.Tm

/-- Three-node burn is preserved by every application context. -/
theorem Step.ledger {s t : Tm} {r : Rule} {c d : Nat}
    (h : Step s t r c d) : size s + c = size t + d + 3 := by
  induction h with
  | root hr => exact hr.ledger
  | appL a hs ih => simp only [size]; omega
  | appR f hs ih => simp only [size]; omega

/-- Integer form of the one-step size law. -/
theorem Step.size_law {s t : Tm} {r : Rule} {c d : Nat}
    (h : Step s t r c d) :
    (c : Int) - (d : Int) = 3 + (size t : Int) - (size s : Int) := by
  have := h.ledger
  omega

theorem Step.copied_zero_iff {s t : Tm} {r : Rule} {c d : Nat}
    (h : Step s t r c d) : c = 0 ↔ r ≠ .w := by
  induction h with
  | root hr => exact hr.copied_zero_iff
  | appL a hs ih => exact ih
  | appR f hs ih => exact ih

theorem Step.dropped_zero_iff {s t : Tm} {r : Rule} {c d : Nat}
    (h : Step s t r c d) : d = 0 ↔ r ≠ .k := by
  induction h with
  | root hr => exact hr.dropped_zero_iff
  | appL a hs ih => exact ih
  | appR f hs ih => exact ih

/-- Counted contextual runs: step count, copied volume and dropped volume.
Volumes add even for steps deep inside a context. -/
inductive Run : Tm → Tm → Nat → Nat → Nat → Prop where
  | refl (s) : Run s s 0 0 0
  | tail {s t u n c d r c' d'} : Run s t n c d → Step t u r c' d' →
      Run s u (n + 1) (c + c') (d + d')

theorem Run.red {s t n c d} (h : Run s t n c d) : Red s t := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih hs

/-- Every finite reduction admits exact natural-number resource counts. -/
theorem Red.counted {s t} (h : Red s t) : ∃ n c d, Run s t n c d := by
  induction h with
  | refl => exact ⟨0, 0, 0, .refl _⟩
  | tail _ hs ih =>
    obtain ⟨n, c, d, hr⟩ := ih
    exact ⟨_, _, _, .tail hr hs⟩

theorem Run.trans {s t u n c d n' c' d'}
    (h : Run s t n c d) (h' : Run t u n' c' d') :
    Run s u (n + n') (c + c') (d + d') := by
  induction h' with
  | refl => simpa using h
  | tail _ hs ih => simpa only [Nat.add_assoc] using Run.tail ih hs

/-- The exact ledger for arbitrary finite runs. -/
theorem Run.ledger {s t : Tm} {n c d : Nat} (h : Run s t n c d) :
    size s + c = size t + d + 3 * n := by
  induction h with
  | refl => simp
  | tail _ hs ih =>
    have hh := hs.ledger
    omega

/-- The [disp] LTC size law, with subtraction interpreted in the integers. -/
theorem Run.size_law {s t : Tm} {n c d : Nat} (h : Run s t n c d) :
    (c : Int) - (d : Int) = 3 * (n : Int) + (size t : Int) - (size s : Int) := by
  have := h.ledger
  omega

/-- Drop-free runs: their burn is paid by copied nodes and input shrinkage. -/
theorem Run.no_k_steps {s t : Tm} {n c : Nat} (h : Run s t n c 0) :
    3 * n = c + size s - size t := by
  have := h.ledger
  omega

/-- No copies and no drops: three times the length is exactly the shrinkage. -/
theorem Run.linear_steps {s t : Tm} {n : Nat} (h : Run s t n 0 0) :
    3 * n = size s - size t := by
  simpa using h.no_k_steps

/-- Strategy-independent lengths for runs between the same endpoints
when both runs fire no K and no W. -/
theorem Run.linear_length {s t : Tm} {n m : Nat}
    (h : Run s t n 0 0) (h' : Run s t m 0 0) : n = m := by
  have := h.ledger
  have := h'.ledger
  omega

/-- A run whose fired rule labels satisfy a specified predicate.
This supplies explicit no-K and no-W interfaces without a compiler invariant. -/
inductive RestrictedRun (allowed : Rule → Prop) : Tm → Tm → Nat → Nat → Nat → Prop where
  | refl (s) : RestrictedRun allowed s s 0 0 0
  | tail {s t u n c d r c' d'} :
      RestrictedRun allowed s t n c d → Step t u r c' d' → allowed r →
      RestrictedRun allowed s u (n + 1) (c + c') (d + d')

theorem RestrictedRun.run {p s t n c d} (h : RestrictedRun p s t n c d) :
    Run s t n c d := by
  induction h with
  | refl => exact .refl _
  | tail _ hs hp ih => exact .tail ih hs

/-- A literal ban on K forces zero dropped volume. -/
theorem RestrictedRun.no_k {s t n c d}
    (h : RestrictedRun (fun r => r ≠ .k) s t n c d) : d = 0 := by
  induction h with
  | refl => rfl
  | tail _ hs hp ih =>
    have := hs.dropped_zero_iff.mpr hp
    omega

/-- A literal ban on both K and W forces both resource volumes to vanish. -/
theorem RestrictedRun.linear {s t n c d}
    (h : RestrictedRun (fun r => r ≠ .k ∧ r ≠ .w) s t n c d) : c = 0 ∧ d = 0 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hs hp ih =>
    have := hs.copied_zero_iff.mpr hp.2
    have := hs.dropped_zero_iff.mpr hp.1
    omega

/-- The no-K size law stated directly with a restriction on fired rules. -/
theorem RestrictedRun.no_k_steps {s t n c d}
    (h : RestrictedRun (fun r => r ≠ .k) s t n c d) :
    3 * n = c + size s - size t := by
  have hr := h.run
  have hd := h.no_k
  subst d
  exact hr.no_k_steps

/-- Strategy independence stated directly with a ban on firing K and W. -/
theorem RestrictedRun.linear_length {s t n c d m c' d'}
    (h : RestrictedRun (fun r => r ≠ .k ∧ r ≠ .w) s t n c d)
    (h' : RestrictedRun (fun r => r ≠ .k ∧ r ≠ .w) s t m c' d') : n = m := by
  obtain ⟨hc, hd⟩ := h.linear
  obtain ⟨hc', hd'⟩ := h'.linear
  have hr := h.run
  have hr' := h'.run
  subst c; subst d; subst c'; subst d'
  exact hr.linear_length hr'

end TreeCalculus.Ltc
