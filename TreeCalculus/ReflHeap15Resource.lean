/-
# Trace based resource interface for finite stores and communication

`r15HeapTrace_peak_append` derives sequential peak composition from the actual
live storage at the phase boundary. Time, cumulative allocations, certificate
encoding and primitive installation are separate counters. The counters use
unary storage units; a consumer choosing a different encoding owes a conversion
bound. `r15HeapDelivery` distinguishes a delivered graph from an expanded tree.

Not proved here. This generic algebra does not price a checker, translator or
evaluator. Such charges must be derived from its operations and execution trace.
-/
import TreeCalculus.Algebra

namespace TreeCalculus
namespace Tree

inductive r15HeapDelivery where
  | graph
  | expanded
  deriving DecidableEq, Repr

/-- An event releases old retained cells after producing its new retained cells.
Workspace is additional temporary live storage; it does not survive the event.
Allocation is cumulative, so an allocated cell can later be released. -/
structure r15HeapEvent where
  steps : Nat := 0
  allocated : Nat := 0
  released : Nat := 0
  retained : Nat := 0
  workspace : Nat := 0
  certificate : Nat := 0
  installation : Nat := 0
  deriving DecidableEq, Repr

abbrev r15HeapTrace := List r15HeapEvent

def r15HeapEvent_next (live : Nat) (e : r15HeapEvent) : Nat :=
  live + e.retained - e.released

def r15HeapTrace_final : Nat → r15HeapTrace → Nat
  | live, [] => live
  | live, e :: es => r15HeapTrace_final (r15HeapEvent_next live e) es

def r15HeapTrace_peak : Nat → r15HeapTrace → Nat
  | live, [] => live
  | live, e :: es => max (live + e.retained + e.workspace)
      (r15HeapTrace_peak (r15HeapEvent_next live e) es)

/-- Explicitly reject releasing storage that was never live. -/
def r15HeapTrace_valid : Nat → r15HeapTrace → Prop
  | _, [] => True
  | live, e :: es => e.released ≤ live + e.retained ∧
      r15HeapTrace_valid (r15HeapEvent_next live e) es

def r15HeapTrace_sum (f : r15HeapEvent → Nat) : r15HeapTrace → Nat
  | [] => 0
  | e :: es => f e + r15HeapTrace_sum f es

theorem r15HeapTrace_sum_append (f : r15HeapEvent → Nat) (xs ys : r15HeapTrace) :
    r15HeapTrace_sum f (xs ++ ys) = r15HeapTrace_sum f xs + r15HeapTrace_sum f ys := by
  induction xs with
  | nil => simp [r15HeapTrace_sum]
  | cons e es ih => simp only [List.cons_append, r15HeapTrace_sum, ih, Nat.add_assoc]

theorem r15HeapTrace_final_append (live : Nat) (xs ys : r15HeapTrace) :
    r15HeapTrace_final live (xs ++ ys) =
      r15HeapTrace_final (r15HeapTrace_final live xs) ys := by
  induction xs generalizing live with
  | nil => rfl
  | cons e es ih => exact ih (r15HeapEvent_next live e)

theorem r15HeapTrace_initial_le_peak (live : Nat) (es : r15HeapTrace) :
    live ≤ r15HeapTrace_peak live es := by
  cases es with
  | nil => exact Nat.le_refl _
  | cons e es =>
    exact Nat.le_trans (by omega : live ≤ live + e.retained + e.workspace)
      (Nat.le_max_left _ _)

/-- Phase two starts with precisely the live cells left by phase one. -/
theorem r15HeapTrace_peak_append (live : Nat) (xs ys : r15HeapTrace) :
    r15HeapTrace_peak live (xs ++ ys) = max (r15HeapTrace_peak live xs)
      (r15HeapTrace_peak (r15HeapTrace_final live xs) ys) := by
  induction xs generalizing live with
  | nil =>
    exact (Nat.max_eq_right (r15HeapTrace_initial_le_peak live ys)).symm
  | cons e es ih =>
    simpa only [List.cons_append, r15HeapTrace_peak, r15HeapTrace_final,
      Nat.max_assoc] using congrArg (max (live + e.retained + e.workspace))
        (ih (r15HeapEvent_next live e))

theorem r15HeapTrace_valid_append (live : Nat) (xs ys : r15HeapTrace) :
    r15HeapTrace_valid live (xs ++ ys) ↔ r15HeapTrace_valid live xs ∧
      r15HeapTrace_valid (r15HeapTrace_final live xs) ys := by
  induction xs generalizing live with
  | nil => simp [r15HeapTrace_valid, r15HeapTrace_final]
  | cons e es ih =>
    simp only [List.cons_append, r15HeapTrace_valid, r15HeapTrace_final, ih, and_assoc]

/-- A report is calculated from a trace, rather than carrying assumed bounds.
Output length is an independently supplied measured encoding length. -/
structure r15HeapResource where
  certificateLength : Nat
  executionSteps : Nat
  allocatedCells : Nat
  liveCells : Nat
  peakCells : Nat
  installationUsed : Nat
  outputKind : r15HeapDelivery
  outputLength : Nat
  deriving DecidableEq, Repr

def r15HeapTrace_resource (initial : Nat) (es : r15HeapTrace)
    (kind : r15HeapDelivery) (outputLength : Nat) : r15HeapResource :=
  ⟨r15HeapTrace_sum r15HeapEvent.certificate es,
   r15HeapTrace_sum r15HeapEvent.steps es,
   r15HeapTrace_sum r15HeapEvent.allocated es,
   r15HeapTrace_final initial es, r15HeapTrace_peak initial es,
   r15HeapTrace_sum r15HeapEvent.installation es, kind, outputLength⟩

/-- Two phases with the same endpoint can retain different actual work. -/
theorem r15HeapTrace_work_control :
    r15HeapTrace_final 2 [⟨3, 1, 0, 1, 4, 7, 0⟩] = 3 ∧
    r15HeapTrace_peak 2 [⟨3, 1, 0, 1, 4, 7, 0⟩] = 7 ∧
    r15HeapTrace_final 2 [⟨8, 1, 0, 1, 0, 7, 0⟩] = 3 ∧
    r15HeapTrace_sum r15HeapEvent.steps [⟨3, 1, 0, 1, 4, 7, 0⟩] ≠
      r15HeapTrace_sum r15HeapEvent.steps [⟨8, 1, 0, 1, 0, 7, 0⟩] := by decide

end Tree
end TreeCalculus
