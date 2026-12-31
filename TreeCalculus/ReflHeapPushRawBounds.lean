/-
# A polynomial envelope in raw benchmark-input token length

These monotonicity proofs apply to the explicit machine bounds already
constructed from actual paths. They do not assume an evaluator cost field.
The larger numeral is used ONLY as a numerical polynomial envelope, never
as a substituted machine input or program execution. External byte I/O and generic evaluator failure remain separate.
-/
import TreeCalculus.ReflHeapPushInstalled
import TreeCalculus.ReflHeapPushSourceRefine
import TreeCalculus.ReflHeapPushFuelRefine

namespace TreeCalculus
namespace Tree

theorem rhpFixedInputSize_mono {j J : Nat} {s t : Tree} (hj : j ≤ J) (hst : s.size ≤ t.size) :
    r15HeapFixedInputSize j s ≤ r15HeapFixedInputSize J t := by
  simp only [r15HeapFixedInputSize, r15HeapFixedArg_size]
  omega

theorem rhpFixedCapacity_mono {j J : Nat} {s t : Tree} (hj : j ≤ J) (hst : s.size ≤ t.size) :
    r15HeapFixedCapacity j s ≤ r15HeapFixedCapacity J t := by
  have hD := rhpFixedInputSize_mono hj hst
  have hB : r15HeapFixedBudget j ≤ r15HeapFixedBudget J :=
    Nat.mul_le_mul_left rps14MultiGroupDoubleCoefficient (Nat.add_le_add_right hj 2)
  dsimp only [r15HeapFixedCapacity]
  omega

theorem rhpFixedSourceWork_mono {j J : Nat} {s t : Tree} (hj : j ≤ J) (hst : s.size ≤ t.size) :
    r15HeapFixedWorkPolynomial j s ≤ r15HeapFixedWorkPolynomial J t := by
  have hD := rhpFixedInputSize_mono hj hst
  have hQ := rhpFixedCapacity_mono hj hst
  have hB : r15HeapFixedBudget j ≤ r15HeapFixedBudget J :=
    Nat.mul_le_mul_left rps14MultiGroupDoubleCoefficient (Nat.add_le_add_right hj 2)
  have hM : 3 * r15HeapFixedBudget j + 1 ≤ 3 * r15HeapFixedBudget J + 1 := by omega
  have hCount : r15HeapFixedEventCount j s ≤ r15HeapFixedEventCount J t := by
    dsimp only [r15HeapFixedEventCount]
    omega
  have hLimit : r15HeapFixedEventLimit j s ≤ r15HeapFixedEventLimit J t :=
    r15HeapLimit_mono hD hQ hM
  exact Nat.mul_le_mul hCount hLimit

theorem rhpFixedReadbackWork_mono {j J : Nat} {s t : Tree} (hj : j ≤ J) (hst : s.size ≤ t.size) :
    rhpFixedReadbackWorkBound j s ≤ rhpFixedReadbackWorkBound J t := by
  have hQ := rhpFixedCapacity_mono hj hst
  have hP := rhpFixedSourceWork_mono hj hst
  have hCode := rhpEncodeBudget_mono hQ r15HeapFixedCode
  have hArgSize : (r15HeapFixedArg j s).size ≤ (r15HeapFixedArg J t).size := by
    simp only [r15HeapFixedArg_size]
    omega
  have hSquare := Nat.pow_le_pow_left (Nat.add_le_add_right hQ 1) 2
  have hArg : rhpEncodeBudget (r15HeapFixedCapacity j s) (r15HeapFixedArg j s) ≤
      rhpEncodeBudget (r15HeapFixedCapacity J t) (r15HeapFixedArg J t) :=
    Nat.mul_le_mul hArgSize (Nat.mul_le_mul_left 64 hSquare)
  dsimp only [rhpFixedReadbackWorkBound, rhpFixedDeliverWorkBound, rhpFixedRootWorkBound]
  omega

def rhpRawPrepareBound (inputLength : Nat) : Nat :=
  3 * r15HeapFixedCode.size + 5 * inputLength +
    rhpFuelRawBudget rps14MultiGroupDoubleCoefficient inputLength + 8

def rhpRawInstalledWorkBound (inputLength : Nat) : Nat :=
  rhpRawPrepareBound inputLength + rhpFixedReadbackWorkBound inputLength (num inputLength)

/-- Actual successful source decoding supplies the input length; successful
preparation supplies its real numeral and exact benchmark argument grammar. -/
theorem rhpReadback_bound_by_raw {xs : List rhpSourceToken} {arg : Tree}
    {sourceSteps sourceAllocated fuelSteps fuelAllocated : Nat} {fuel : rhpUnary}
    (hS : rhpSourceExec (.read xs []) sourceSteps sourceAllocated (.done arg))
    (hF : rhpFuelExec (.boot (rhpUnaryOf rps14MultiGroupDoubleCoefficient) [] arg)
      fuelSteps fuelAllocated (.done fuel)) :
    ∃ j s, xs = rhpSourceWire (r15HeapFixedArg j s) ∧
      arg = r15HeapFixedArg j s ∧ fuel = rhpUnaryOf (r15HeapFixedBudget j + 1) ∧
      rhpFixedReadbackWorkBound j s ≤ rhpFixedReadbackWorkBound xs.length (num xs.length) := by
  obtain ⟨j, s, harg, hfuel⟩ := rhpFuel_success_inverse hF
  have hxs := rhpSource_success_inverse hS
  have hsize := rhpSource_success_size hS
  have hsize' : j + s.size + 4 = xs.length := by
    simpa only [harg, r15HeapFixedArg_size] using hsize
  have hj : j ≤ xs.length := by omega
  have hs : s.size ≤ (num xs.length).size := by
    rw [rps14MultiGroupDouble_num_size]
    omega
  exact ⟨j, s, by simpa only [harg] using hxs, harg,
    by simpa only [rhpUnaryOf_length, r15HeapFixedBudget] using hfuel,
    rhpFixedReadbackWork_mono hj hs⟩


/-- An explicit degree-at-most-five envelope in raw token length. All
coefficient/program-size terms are fixed constants, independent of input.
This is algebra on the actual-path bound, not a substituted evaluation. -/
theorem rhpRawInstalledWorkBound_formula (L : Nat) :
    let C := rps14MultiGroupDoubleCoefficient
    let D := r15HeapFixedCode.size + 2 * L + 5
    let B := C * (L + 2)
    let Q := D + 3 * B + 1
    rhpRawInstalledWorkBound L =
      3 * r15HeapFixedCode.size + 5 * L + ((C + 3) * (L + 3) + C + 4) + 8 +
        (D * (64 * (Q + 1) ^ 2) +
          32 * ((D + 16 * (3 * B + 1) + 5) * (100 * (D + Q + (3 * B + 1) + 1) ^ 4)) +
          35 * (Q + 1) ^ 2 + 26) := by
  dsimp only
  have hArg : (r15HeapFixedArg L (num L)).size = 2 * L + 5 := by
    simp only [r15HeapFixedArg_size, rps14MultiGroupDouble_num_size]
    omega
  have hD : r15HeapFixedInputSize L (num L) = r15HeapFixedCode.size + 2 * L + 5 := by
    simp only [r15HeapFixedInputSize, hArg]
    omega
  have hQ : r15HeapFixedCapacity L (num L) =
      (r15HeapFixedCode.size + 2 * L + 5) +
        3 * (rps14MultiGroupDoubleCoefficient * (L + 2)) + 1 := by
    simp only [r15HeapFixedCapacity, hD, r15HeapFixedBudget]
  have hP : r15HeapFixedWorkPolynomial L (num L) =
      ((r15HeapFixedCode.size + 2 * L + 5) +
        16 * (3 * (rps14MultiGroupDoubleCoefficient * (L + 2)) + 1) + 5) *
      (100 * ((r15HeapFixedCode.size + 2 * L + 5) +
        ((r15HeapFixedCode.size + 2 * L + 5) +
          3 * (rps14MultiGroupDoubleCoefficient * (L + 2)) + 1) +
        (3 * (rps14MultiGroupDoubleCoefficient * (L + 2)) + 1) + 1) ^ 4) := by
    simp only [r15HeapFixedWorkPolynomial, r15HeapFixedEventCount, r15HeapFixedEventLimit,
      r15HeapEventLimit, hD, hQ, r15HeapFixedBudget]
  simp only [rhpRawInstalledWorkBound, rhpRawPrepareBound, rhpFuelRawBudget,
    rhpFixedReadbackWorkBound, rhpFixedDeliverWorkBound, rhpFixedRootWorkBound,
    rhpEncodeBudget, hQ, hP, hArg, Nat.add_mul, Nat.mul_add]
  omega

end Tree
end TreeCalculus
