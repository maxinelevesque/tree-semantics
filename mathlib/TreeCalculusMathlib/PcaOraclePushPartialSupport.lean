/-
# Finite answered-table support for blocking partial-oracle computation

Every successful run replays with exactly its original work and answered
trace against an explicit finite table extracted FROM THAT RUN. The table
is a graph subfunction of the original oracle. It never fills an unobserved
argument with false/zero. Consistency of repeated entries follows from the
actual oracle's single-valued partial answers, rather than a selection rule.

The lookup is ordinary primitive recursive as an Option-valued function;
interpreting no entry as blocking gives an ordinary partial-recursive oracle.
Thus the finite-support construction connects to the actual ordinary/tree
compiler while keeping acquisition of the oracle answers outside that claim.

Not proved here. No algorithm obtains an arbitrary oracle's transcript or
decides its domain. Table lookup can decide absence from THIS FINITE TABLE,
which says nothing about absence from the original oracle. No topos,
domain-theoretic category or uniform runtime bound is claimed.
-/
import TreeCalculusMathlib.PcaOraclePushPartialOrdinary

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

theorem popPartialExec_trace_transfer {O P : Nat →. Nat} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs)
    (hP : popPartialAnswers P qs) : popPartialExec P e n r w qs := by
  revert hP
  induction h with
  | zero n => intro _; exact .zero n
  | succ n => intro _; exact .succ n
  | left n => intro _; exact .left n
  | right n => intro _; exact .right n
  | @oracle a b _ => intro hP; exact .oracle (hP (a, b) (by simp))
  | pair hf hg ihf ihg =>
    intro hP
    exact .pair (ihf (fun p hp => hP p (by simp [hp])))
      (ihg (fun p hp => hP p (by simp [hp])))
  | comp hg hf ihg ihf =>
    intro hP
    exact .comp (ihg (fun p hp => hP p (by simp [hp])))
      (ihf (fun p hp => hP p (by simp [hp])))
  | precZero hf ih => intro hP; exact .precZero (ih hP)
  | precSucc hp hg ihp ihg =>
    intro hP
    exact .precSucc (ihp (fun p hp => hP p (by simp [hp])))
      (ihg (fun p hp => hP p (by simp [hp])))
  | rfindZero hf ih => intro hP; exact .rfindZero (ih hP)
  | rfindStep hf hn ht ihf iht =>
    intro hP
    exact .rfindStep (ihf (fun p hp => hP p (by simp [hp]))) hn
      (iht (fun p hp => hP p (by simp [hp])))

def popPartialLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (a, r) :: qs, n => if n = a then some r else popPartialLookup qs n

def popPartialTable (qs : List (Nat × Nat)) (n : Nat) : Part Nat :=
  Part.ofOption (popPartialLookup qs n)

theorem popPartialTable_sound (O : Nat →. Nat) (qs : List (Nat × Nat)) :
    popPartialAnswers O qs → ∀ n r, r ∈ popPartialTable qs n → r ∈ O n := by
  induction qs with
  | nil => intro hv n r h; simp [popPartialTable, popPartialLookup] at h
  | cons p qs ih =>
    rcases p with ⟨a, b⟩
    intro hv n r h
    by_cases hn : n = a
    · have he : r = b := by simpa [popPartialTable, popPartialLookup, hn] using h
      subst r
      simpa only [hn] using hv (a, b) (by simp)
    · have ht : r ∈ popPartialTable qs n := by
        simpa [popPartialTable, popPartialLookup, hn] using h
      exact ih (fun p hp => hv p (by simp [hp])) n r ht

theorem popPartialTable_covers (O : Nat →. Nat) (qs : List (Nat × Nat)) :
    popPartialAnswers O qs → popPartialAnswers (popPartialTable qs) qs := by
  induction qs with
  | nil => intro hv p hp; cases hp
  | cons p qs ih =>
    rcases p with ⟨a, b⟩
    intro hv p hp
    rcases p with ⟨n, r⟩
    by_cases hn : n = a
    · have hr : r ∈ O n := hv (n, r) hp
      have hb : b ∈ O n := by simpa only [hn] using hv (a, b) (by simp)
      have he : r = b := Part.mem_unique hr hb
      simp [popPartialTable, popPartialLookup, hn, he]
    · have hp' : (n, r) ∈ qs := by simpa [hn, Ne.symm hn] using hp
      have ht := ih (fun p hp => hv p (by simp [hp])) (n, r) hp'
      simpa [popPartialTable, popPartialLookup, hn] using ht

theorem popPartialLookup_primrec (qs : List (Nat × Nat)) : Primrec (popPartialLookup qs) := by
  induction qs with
  | nil => exact Primrec.const none
  | cons p qs ih =>
    rcases p with ⟨a, r⟩
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a))
      (Primrec.const (some r)) ih

theorem popPartialTable_partrec (qs : List (Nat × Nat)) : Nat.Partrec (popPartialTable qs) := by
  apply Partrec.nat_iff.mp
  exact Computable.ofOption (popPartialLookup_primrec qs).to_comp

/-- Constructive finite support of THIS successful execution, including its cost.
The table is computed from the supplied finite trace, not from the whole oracle. -/
theorem popPartialExec_finite_support {O : Nat →. Nat} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs) :
    popPartialExec (popPartialTable qs) e n r w qs ∧ popPartialExt (popPartialTable qs) O := by
  have hv := popPartialExec_answers h
  exact ⟨popPartialExec_trace_transfer h (popPartialTable_covers O qs hv),
    popPartialTable_sound O qs hv⟩

theorem popPartialEval_finite_support (O : Nat →. Nat) (e : popCode) (n r : Nat)
    (h : r ∈ popPartialEval O e n) : ∃ w qs,
    popPartialExec (popPartialTable qs) e n r w qs ∧
      popPartialExt (popPartialTable qs) O ∧ Nat.Partrec (popPartialTable qs) := by
  obtain ⟨w, qs, hr⟩ := popPartialExec_complete O e n r h
  have hs := popPartialExec_finite_support hr
  exact ⟨w, qs, hs.1, hs.2, popPartialTable_partrec qs⟩

/-- Both directions of finite answered-table support; the reverse direction
uses information extension, not a test of whether any oracle query is absent. -/
theorem popPartialEval_finite_iff (O : Nat →. Nat) (e : popCode) (n r : Nat) :
    r ∈ popPartialEval O e n ↔ ∃ qs : List (Nat × Nat),
      popPartialExt (popPartialTable qs) O ∧ r ∈ popPartialEval (popPartialTable qs) e n := by
  constructor
  · intro h
    obtain ⟨w, qs, hr, hs, _⟩ := popPartialEval_finite_support O e n r h
    exact ⟨qs, hs, popPartialExec_sound hr⟩
  · rintro ⟨qs, hs, hr⟩
    exact popPartialEval_mono hs e n r hr

theorem popPartialRaw_finite_iff (O : Nat →. Nat) (e n r : Nat) :
    r ∈ popPartialRawEval O e n ↔ ∃ qs : List (Nat × Nat),
      popPartialExt (popPartialTable qs) O ∧
        r ∈ popPartialRawEval (popPartialTable qs) e n :=
  popPartialEval_finite_iff O (popDecode e) n r

/-- A finite table has an actual ordinary compiler; the existential does not
obtain the trace's answers from the original oracle. -/
theorem popPartialFinite_compile (qs : List (Nat × Nat)) :
    ∃ C : Nat → Nat.Partrec.Code, Primrec C ∧
      ∀ e n, (C e).eval n = popPartialRawEval (popPartialTable qs) e n :=
  popPartialOrdinary_compile _ (popPartialTable_partrec qs)

end TreeCalculus.Bridge
