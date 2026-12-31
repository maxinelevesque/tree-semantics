/-
# Acyclicity, serialized reference capacity, and charged prefix traversal

The bounds count literal unary indices and linear lookup/append traversals.
Endpoint equality, old seed validation, allocation, and EvalC runtime are
separate resources. Neither unfolded proof size nor materialized endpoint size
is identified with this polynomial store-traversal bound.

Not proved here. Compilation and a full serialized checker runtime bound.
-/
import TreeCalculus.GatDag15

namespace TreeCalculus
namespace Gat

def r15DagEarlier («prefix» : Nat) : r15DagNode → Prop
  | .base _ => True
  | .copy i => i < «prefix»
  | .mp i j => i < «prefix» ∧ j < «prefix»

def r15DagAcyclic : Nat → List r15DagNode → Prop
  | _, [] => True
  | n, a :: rest => r15DagEarlier n a ∧ r15DagAcyclic (n + 1) rest

theorem r15DagStep_earlier {Ax a : Tree} {s : r15DagStore} {n : r15DagNode}
    (h : r15DagStep Ax s n = some a) : r15DagEarlier s.length n := by
  cases n with
  | base p => trivial
  | copy i => exact r15DagLookup_range h
  | mp i j =>
    cases hi : r15DagLookup s i with
    | none => simp [r15DagStep, hi] at h
    | some f =>
      cases hj : r15DagLookup s j with
      | none => simp [r15DagStep, hi, hj] at h
      | some b => exact ⟨r15DagLookup_range hi, r15DagLookup_range hj⟩

/-- Successful runs allocate exactly one sentence slot per instruction. -/
theorem r15DagRun_length {Ax : Tree} (ns : List r15DagNode) {s out : r15DagStore}
    (h : r15DagRun Ax s ns = some out) : out.length = s.length + ns.length := by
  induction ns generalizing s with
  | nil => simp only [r15DagRun, Option.some.injEq] at h; subst out; simp
  | cons n ns ih =>
    cases hn : r15DagStep Ax s n with
    | none => simp [r15DagRun, hn] at h
    | some a =>
      have hh := ih (s := s ++ [a]) (by simpa [r15DagRun, hn] using h)
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega

/-- Acyclicity is derived from the executable checker, not assumed by its input. -/
theorem r15DagRun_acyclic {Ax : Tree} (ns : List r15DagNode) {s out : r15DagStore}
    (h : r15DagRun Ax s ns = some out) : r15DagAcyclic s.length ns := by
  induction ns generalizing s with
  | nil => trivial
  | cons n ns ih =>
    cases hn : r15DagStep Ax s n with
    | none => simp [r15DagRun, hn] at h
    | some a =>
      refine ⟨r15DagStep_earlier hn, ?_⟩
      have hh := ih (s := s ++ [a]) (by simpa [r15DagRun, hn] using h)
      simpa using hh

theorem r15DagEarlier_reference_size {«prefix» : Nat} {n : r15DagNode}
    (h : r15DagEarlier «prefix» n) : r15DagReferenceSize n ≤ 2 * «prefix» := by
  cases n <;> simp only [r15DagEarlier, r15DagReferenceSize] at * <;> omega

def r15DagReferenceTotal : List r15DagNode → Nat
  | [] => 0
  | n :: ns => r15DagReferenceSize n + r15DagReferenceTotal ns

/-- A conservative quadratic bound includes every actual encoded reference. -/
theorem r15Dag_reference_capacity (ns : List r15DagNode) (start : Nat)
    (h : r15DagAcyclic start ns) :
    r15DagReferenceTotal ns ≤ 2 * ns.length * (start + ns.length) := by
  induction ns generalizing start with
  | nil => simp [r15DagReferenceTotal]
  | cons n ns ih =>
    have hn := r15DagEarlier_reference_size h.1
    have hh := ih (start + 1) h.2
    simp only [r15DagReferenceTotal, List.length_cons]
    have he : start + 1 + ns.length = start + (ns.length + 1) := by omega
    rw [he] at hh
    calc
      r15DagReferenceSize n + r15DagReferenceTotal ns ≤
          2 * start + 2 * ns.length * (start + (ns.length + 1)) := Nat.add_le_add hn hh
      _ ≤ 2 * (ns.length + 1) * (start + (ns.length + 1)) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega

/-- Majorant for all list traversals in a run, before checking endpoints/seeds. -/
def r15DagStoreTraversal : Nat → Nat → Nat
  | _, 0 => 0
  | start, n + 1 => 3 * (start + 1) + r15DagStoreTraversal (start + 1) n

theorem r15DagStoreTraversal_bound (n start : Nat) :
    r15DagStoreTraversal start n ≤ 3 * n * (start + n + 1) := by
  induction n generalizing start with
  | zero => simp [r15DagStoreTraversal]
  | succ n ih =>
    have hh := ih (start + 1)
    have he : start + 1 + n + 1 = start + (n + 1) + 1 := by omega
    rw [he] at hh
    simp only [r15DagStoreTraversal]
    calc
      3 * (start + 1) + r15DagStoreTraversal (start + 1) n ≤
          3 * (start + 1) + 3 * n * (start + (n + 1) + 1) := Nat.add_le_add_left hh _
      _ ≤ 3 * (n + 1) * (start + (n + 1) + 1) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega

end Gat
end TreeCalculus
