/-
# Diamond rewriting: unique normal forms and exact run lengths

This module is independent of net representations. **`Ars.Run.unique`** says
that two runs to normal forms have the same endpoint and length.
**`Ars.Run.bound`** says that, given a run of length `n` to a normal form,
every other finite run has length at most `n` and has a residual run to that
same normal form. **`Ars.no_infinite_run`** excludes an infinite reduction
from a weakly normalizing object. The sole rewriting assumption is the
one-step diamond property, including the equal-successor alternative.
No finiteness, polarity, or termination premise is added to that diamond assumption.

Not proved here. No interaction-net diamond is established in this module;
the abstract results require that property as an explicit hypothesis.
`IxConfluence` supplies it for well-formed nets and checked deterministic tables.
-/

namespace TreeCalculus.Ix.Ars

variable {A : Type} {R : A → A → Prop}

/-- Distinct one-step successors have a common one-step successor. -/
def Diamond (R : A → A → Prop) : Prop :=
  ∀ {a b c}, R a b → R a c → b = c ∨ ∃ d, R b d ∧ R c d

/-- No outgoing step. -/
def Normal (R : A → A → Prop) (a : A) : Prop := ∀ b, ¬ R a b

/-- A run with its exact number of steps. -/
inductive Run (R : A → A → Prop) : A → Nat → A → Prop where
  | refl (a) : Run R a 0 a
  | step {a b c n} : R a b → Run R b n c → Run R a (n + 1) c

theorem Run.trans {a b c : A} {m n : Nat} (h : Run R a m b) (g : Run R b n c) :
    Run R a (m + n) c := by
  induction h with
  | refl => simpa using g
  | step s _ ih => rw [Nat.add_right_comm]; exact .step s (ih g)

theorem Run.single {a b : A} (h : R a b) : Run R a 1 b := .step h (.refl b)

theorem Run.of_normal {a b : A} {n : Nat} (h : Run R a n b) (ha : Normal R a) :
    n = 0 ∧ b = a := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step s _ => exact False.elim (ha _ s)

/-- Any first step consumes exactly one step of a finishing run. -/
theorem Run.residual (hd : Diamond R) {a f c : A} {n : Nat}
    (h : Run R a n f) (hf : Normal R f) (s : R a c) :
    ∃ m, n = m + 1 ∧ Run R c m f := by
  induction h generalizing c with
  | refl => exact False.elim (hf _ s)
  | @step a b f k hab hbf ih =>
    rcases hd hab s with e | ⟨d, hbd, hcd⟩
    · subst c
      exact ⟨k, rfl, hbf⟩
    · obtain ⟨j, rfl, hdf⟩ := ih hf hbd
      exact ⟨j + 1, rfl, .step hcd hdf⟩

/-- **Every run is bounded by a finishing run**, and its remaining distance
to the same normal form is exactly the difference of the lengths. -/
theorem Run.bound (hd : Diamond R) {a f c : A} {n k : Nat}
    (h : Run R a n f) (hf : Normal R f) (g : Run R a k c) :
    k ≤ n ∧ Run R c (n - k) f := by
  induction g generalizing n with
  | refl => exact ⟨Nat.zero_le _, by simpa using h⟩
  | @step a b c k hab _ ih =>
    obtain ⟨m, rfl, hbf⟩ := h.residual hd hf hab
    obtain ⟨hk, hcf⟩ := ih hbf
    exact ⟨Nat.succ_le_succ hk, by simpa using hcf⟩

/-- **Normal forms and finishing lengths are unique**, under just the
one-step diamond property. -/
theorem Run.unique (hd : Diamond R) {a f g : A} {n k : Nat}
    (h : Run R a n f) (hf : Normal R f) (h' : Run R a k g) (hg : Normal R g) :
    k = n ∧ g = f := by
  obtain ⟨hkn, hgf⟩ := h.bound hd hf h'
  obtain ⟨hnk, _⟩ := h'.bound hd hg h
  have he : k = n := Nat.le_antisymm hkn hnk
  subst k
  have hz := hgf.of_normal hg
  exact ⟨rfl, hz.2.symm⟩

/-- A finite prefix of a putative infinite run. -/
theorem run_prefix (s : Nat → A) (hs : ∀ i, R (s i) (s (i + 1))) (n : Nat) :
    Run R (s 0) n (s n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simpa [Nat.add_comm] using ih.trans (Run.single (hs n))

/-- **Weak normalization excludes every infinite run.** -/
theorem no_infinite_run (hd : Diamond R) {a f : A} {n : Nat}
    (h : Run R a n f) (hf : Normal R f) :
    ¬ ∃ s : Nat → A, s 0 = a ∧ ∀ i, R (s i) (s (i + 1)) := by
  rintro ⟨s, h0, hs⟩
  have hp := run_prefix s hs (n + 1)
  rw [h0] at hp
  have hb := (h.bound hd hf hp).1
  exact Nat.not_succ_le_self n hb

end TreeCalculus.Ix.Ars
