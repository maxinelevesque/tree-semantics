/-
# Explicit fifth-degree peak bound including raw input and fixed program data

The initial linked-bit/program-data footprint is dominated by the SAME fixed
coefficient as actual transition work. Combining that inequality with the
actual whole-pipeline allocation path gives peak ≤17*K*(inputBits+1)^5.
Malformed inputs retain all spent work.

Not proved here: physical packed-byte I/O, compiler execution, host runtime,
or language-wide implementation bounds.
-/
import TreeCalculus.ReflHeapPushBinaryPolynomial

namespace TreeCalculus
namespace Tree

theorem rhpBinaryInitial_quintic (bs : List Bool) :
    rhpBinaryInitial bs ≤ rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5 := by
  let A := r15HeapFixedCode.size + rps14MultiGroupDoubleCoefficient + 100
  let X := bs.length + 1
  let Z := 17 * A
  have hA : 100 ≤ A := by dsimp only [A]; omega
  have fifth (n : Nat) (hn : 1 ≤ n) : n ≤ n ^ 5 := by
    have grow (i : Nat) : n ^ i ≤ n ^ (i + 1) := by
      have h := Nat.mul_le_mul_left (n ^ i) hn
      simpa only [Nat.mul_one, Nat.pow_succ] using h
    simpa only [Nat.pow_one] using
      Nat.le_trans (grow 1) (Nat.le_trans (grow 2) (Nat.le_trans (grow 3) (grow 4)))
  have hZ : 1 ≤ Z := by dsimp only [Z]; omega
  have hZ5 := fifth Z hZ
  have hZC : Z ^ 5 ≤ 60000 * Z ^ 5 := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (Z ^ 5) (show 1 ≤ 60000 by decide)
  have hK : 4 * A ≤ rhpBinaryPolynomialCoefficient := by
    have h4 : 4 * A ≤ Z := by dsimp only [Z]; omega
    have he : rhpBinaryPolynomialCoefficient = 60000 * Z ^ 5 := rfl
    rw [he]
    exact Nat.le_trans h4 (Nat.le_trans hZ5 hZC)
  have hConst : 2 * r15HeapFixedCode.size + 2 * rps14MultiGroupDoubleCoefficient + 320 ≤ 4 * A := by
    dsimp only [A]
    omega
  have hMul := Nat.mul_le_mul_right bs.length (show 2 ≤ 4 * A by omega)
  have hExpand : 4 * A * X = 4 * A * bs.length + 4 * A := by
    dsimp only [X]
    rw [Nat.mul_add, Nat.mul_one]
  have hInitial : rhpBinaryInitial bs ≤ 4 * A * X := by
    rw [hExpand]
    dsimp only [rhpBinaryInitial]
    omega
  have hX5 : X ≤ X ^ 5 := fifth X (by dsimp only [X]; omega)
  exact Nat.le_trans hInitial (Nat.mul_le_mul hK hX5)

/-- The original raw-input path, runner equation, safe exact outcome and
allocation are retained; this adds the explicit bound on its actual peak. -/
theorem rhpBinaryRaw_peak_quintic (bs : List Bool) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpBinaryExec (rhpBinaryStart bs) steps allocated d ∧
      rhpBinaryRunFor steps (rhpBinaryStart bs) = (allocated, d) ∧ rhpBinaryOutcome bs d ∧
      steps ≤ rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5 ∧
      allocated ≤ 16 * (rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBinaryInitial bs) es ∧
      r15HeapTrace_peak (rhpBinaryInitial bs) es = rhpBinaryInitial bs + allocated ∧
      r15HeapTrace_peak (rhpBinaryInitial bs) es ≤
        17 * (rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5) := by
  obtain ⟨d, steps, allocated, es, hp, hrun, hout, ht, ha, hn, hsum, hv, hpeak⟩ := rhpBinaryRaw_quintic bs
  have hInitial := rhpBinaryInitial_quintic bs
  refine ⟨d, steps, allocated, es, hp, hrun, hout, ht, ha, hn, hsum, hv, hpeak, ?_⟩
  rw [hpeak]
  omega

end Tree
end TreeCalculus
