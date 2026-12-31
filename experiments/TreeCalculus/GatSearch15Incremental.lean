/-
# Retained exact-size search strata

This module gives a persistent, explicit state for the exact-size grammar
already used by the round-14 replacement.  Extending a state appends one new
stratum; old candidates are not regenerated.  The state is an ordinary Lean
list and its stored constructor cells are charged separately from the
first-order search runtime.

The original `gpwSearch` contract is Boolean bounded-provability agreement.
Its height enumeration and the size enumeration have different orders, so
first-witness identity is not claimed.

Not proved here: a first-order compiled encoder/decoder for arbitrary retained
states, a theorem that arbitrary `gpwVal` numeral trees are well-formed binary
encodings, and a strict amortized speedup for all query workloads.  The
round-14 binary entrypoint accepts malformed trees by interpreting them via
`gpwVal`; the natural-number API below is restricted to canonical values.
-/
import TreeCalculus.GatSearchClosedSizedSearch

namespace TreeCalculus
namespace Gat

/-- A retained prefix represents exactly all strata through `bound`. -/
structure r15SearchState where
  bound : Nat
  candidates : List Tree

/-- The empty state has no candidates; tree sizes start at one. -/
def r15SearchEmpty : r15SearchState := ⟨0, []⟩

/-- Append the next exact-size stratum to an already retained prefix. -/
def r15SearchExtend (st : r15SearchState) : r15SearchState :=
  ⟨st.bound + 1, st.candidates ++ gsc14Sized (st.bound + 1)⟩

/-- Build a state by successive extensions, with no reconstruction of its
previous candidate list. -/
def r15SearchBuild : Nat → r15SearchState
  | 0 => r15SearchEmpty
  | n + 1 => r15SearchExtend (r15SearchBuild n)

theorem r15SearchBuild_bound (n : Nat) : (r15SearchBuild n).bound = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [r15SearchBuild, r15SearchExtend, ih]

theorem r15SearchBuild_candidates (n : Nat) :
    (r15SearchBuild n).candidates = gsc14SizedAll n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [r15SearchBuild, r15SearchExtend]
    rw [ih]
    rfl

theorem r15SearchState_mem_exact (st : r15SearchState)
    (h : st.candidates = gsc14SizedAll st.bound) (t : Tree) :
    t ∈ st.candidates ↔ t.size ≤ st.bound := by
  rw [h]
  exact gsc14SizedAll_mem st.bound t

/-- Extension keeps the old prefix literally as its left sublist. -/
theorem r15SearchExtend_retains (st : r15SearchState) :
    st.candidates <+ (r15SearchExtend st).candidates := by
  exact List.Sublist.append_left _ _

/-- A newly appended stratum has no member in the old prefix, hence extension
introduces no duplicates across the boundary. -/
theorem r15SearchExtend_disjoint (n : Nat) :
    ∀ t, t ∈ gsc14SizedAll n → t ∈ gsc14Sized (n+1) → False := by
  intro t hold hnew
  have hsOld := (gsc14SizedAll_mem n t).1 hold
  have hsNew := (gsc14Sized_mem (n+1) t).1 hnew
  omega

/-- Across successive extensions, candidate size strata are pairwise
disjoint.  Within-stratum uniqueness is not needed for answer correctness;
this theorem states the exact cross-stratum guarantee. -/
theorem r15SearchBuild_disjoint (i j : Nat) (hij : i < j) :
    ∀ a b, a ∈ gsc14Sized (i+1) → b ∈ gsc14Sized (j+1) → a ≠ b := by
  intro a b ha hb heq
  subst b
  have hsa := (gsc14Sized_mem (i+1) a).1 ha
  have hsb := (gsc14Sized_mem (j+1) a).1 hb
  omega

/-- Retained-state search runs exactly the direct exact-size enumerator on
the stored state. -/
def r15SearchQuery (Ax : Tree) (st : r15SearchState) (s : Tree) : Bool :=
  st.candidates.any (gpwAccept Ax st.bound s)

theorem r15SearchBuild_answer (Ax : Tree) (n : Nat) (s : Tree) :
    r15SearchQuery Ax (r15SearchBuild n) s = gpwSearch Ax n s := by
  rw [r15SearchQuery, r15SearchBuild_candidates]
  exact gsc14Sized_answer Ax n s

/-- Resuming at `m` constructs the same state as a fresh build at `n`, when
the retained state already reached `m` and `n ≤ m`. -/
theorem r15SearchBuild_resume (n m : Nat) (h : n ≤ m) :
    (r15SearchBuild n).candidates <+ (r15SearchBuild m).candidates := by
  rw [r15SearchBuild_candidates, r15SearchBuild_candidates]
  induction h with
  | refl => exact List.Sublist.refl _
  | @step m h ih =>
    exact ih.trans (List.Sublist.append_left _ _)

/-- Unsuccessful bound zero followed by a successful bound five. -/
theorem r15Search_failed_then_success :
    r15SearchQuery .leaf (r15SearchBuild 0) .leaf = false ∧
      r15SearchQuery .leaf (r15SearchBuild 5)
        (gpwImp .leaf (gpwImp .leaf .leaf)) = true := by
  constructor
  · rw [r15SearchBuild_answer]
    exact gsc14SizedSearch_example
  · rw [r15SearchBuild_answer]
    exact decide_eq_true (gpwSearch_iff.2
      ⟨gpwPK .leaf .leaf, 5, GpwChkR.k .leaf .leaf .leaf, by omega⟩)

/-- The concrete success is at the final candidate of the retained list.
This identifies a last-success witness without claiming its position is the
same as the old height enumeration's witness. -/
theorem r15Search_last_candidate_success :
    (gsc14SizedAll 5).getLast? = some (gpwImp .leaf (gpwImp .leaf .leaf)) := by
  decide

/-- Canonical numeral validation: arbitrary malformed trees are rejected by
the predicate, while `gpwN` values decode to their indicated natural. -/
def r15SearchCanonical (n : Nat) (t : Tree) : Bool := decide (t = gpwN n)

theorem r15Search_canonical_numeral (n : Nat) :
    r15SearchCanonical n (gpwN n) = true := by
  simp [r15SearchCanonical]

theorem r15Search_malformed_rejected :
    r15SearchCanonical 0 (.stem .leaf) = false := by
  decide

/-- Storage size of an explicit state is the sum of the stored candidate
tree sizes plus the list spine.  This is a representation metric, separate
from `EvalC` work. -/
def r15SearchStorage : r15SearchState → Nat
  | st => st.candidates.foldl (fun z t => z + t.size) st.candidates.length

theorem r15SearchStorage_append (st : r15SearchState) :
    r15SearchStorage (r15SearchExtend st) =
      (st.candidates ++ gsc14Sized (st.bound+1)).foldl
        (fun z t => z+t.size) (st.candidates ++ gsc14Sized (st.bound+1)).length := rfl

/-- Exact answer preservation over a compiled-query contract; this theorem
does not make the Lean list a free runtime cache. -/
theorem r15Search_compiled_answer (Ax kN s : Tree) (k : Nat)
    (hk : gpwVal kN = k) :
    (r15SearchQuery Ax (r15SearchBuild k) s = true ↔ gpwPrv Ax k s) := by
  rw [r15SearchBuild_answer]
  exact gpwSearch_iff

end Gat
end TreeCalculus
