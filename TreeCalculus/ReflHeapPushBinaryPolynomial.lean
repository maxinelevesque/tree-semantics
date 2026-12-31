/-
# An actual-path fifth-degree bound in raw linked-bit input length

This is algebra on the bound obtained from the paid binary/source/fuel/
recursive-evaluator/wire/readback execution. The coefficient depends ONLY
on the fixed program. No resource annotation or substituted input execution
is an assumption. The same valid-family path retains the ordinary 2^j run.

Not proved here: physical packed-byte I/O, compiler execution, host runtime,
language-wide extraction.
-/
import TreeCalculus.ReflHeapPushBinary

namespace TreeCalculus
namespace Tree

def rhpBinaryPolynomialCoefficient : Nat :=
  60000 * (17 * (r15HeapFixedCode.size + rps14MultiGroupDoubleCoefficient + 100)) ^ 5

/-- In particular, the paid whole-pipeline bound is a genuine fifth-degree
numerical envelope in the declared raw bit-list input representation. -/
theorem rhpBinaryWorkBound_quintic (L : Nat) :
    rhpBinaryWorkBound L ≤ rhpBinaryPolynomialCoefficient * (L + 1) ^ 5 := by
  let C := rps14MultiGroupDoubleCoefficient
  let A := r15HeapFixedCode.size + C + 100
  let X := L + 1
  let U := A * X
  let Z := 17 * U
  let D := r15HeapFixedCode.size + 2 * L + 5
  let B := C * (L + 2)
  let Q := D + 3 * B + 1
  let M := 3 * B + 1
  let linear := 3 * r15HeapFixedCode.size + 8 * L + (C + 3) * (L + 3) + C + 15
  have hFormula : rhpBinaryWorkBound L = linear + D * (64 * (Q + 1) ^ 2) +
      32 * ((D + 16 * M + 5) * (100 * (D + Q + M + 1) ^ 4)) + 35 * (Q + 1) ^ 2 + 26 := by
    have h := rhpRawInstalledWorkBound_formula L
    dsimp only at h
    dsimp only [rhpBinaryWorkBound]
    rw [h]
    dsimp only [linear, D, B, Q, M, C]
    omega
  have hA : 100 ≤ A := by dsimp only [A]; omega
  have hX : 1 ≤ X := by dsimp only [X]; omega
  have hAX : A ≤ U := by
    have h := Nat.mul_le_mul_left A hX
    simpa only [U, Nat.mul_one] using h
  have hXU : X ≤ U := by
    have h := Nat.mul_le_mul_right X (show 1 ≤ A by omega)
    simpa only [U, Nat.one_mul] using h
  have hU : 100 ≤ U := by omega
  have hL : L ≤ U := by dsimp only [X] at hXU; omega
  have hCode : r15HeapFixedCode.size ≤ U := by dsimp only [A] at hA hAX; omega
  have hC : C + 15 ≤ U := by dsimp only [A] at hAX; omega
  have hD : D ≤ U := by
    have hmul := Nat.mul_le_mul_right L (show 2 ≤ A by omega)
    have hbase : r15HeapFixedCode.size + 5 ≤ A := by dsimp only [A]; omega
    dsimp only [D, U, X]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB : B ≤ 2 * U := by
    calc
      B = C * (L + 2) := rfl
      _ ≤ A * (2 * X) := Nat.mul_le_mul (by dsimp only [A]; omega) (by dsimp only [X]; omega)
      _ = 2 * U := by dsimp only [U]; ac_rfl
  have hQ : Q + 1 ≤ 9 * U := by dsimp only [Q]; omega
  have hM : M ≤ 7 * U := by dsimp only [M]; omega
  have hInside : D + Q + M + 1 ≤ Z := by dsimp only [Z]; omega
  have hDZ : D ≤ Z := by dsimp only [Z]; omega
  have hQZ : Q + 1 ≤ Z := by dsimp only [Z]; omega
  have hMZ : M ≤ Z := by dsimp only [Z]; omega
  have hZ : 5 ≤ Z := by dsimp only [Z]; omega
  have hCount : D + 16 * M + 5 ≤ 18 * Z := by omega
  have hFuelLinear : (C + 3) * (L + 3) ≤ 3 * U := by
    calc
      _ ≤ A * (3 * X) := Nat.mul_le_mul (by dsimp only [A]; omega) (by dsimp only [X]; omega)
      _ = 3 * U := by dsimp only [U]; ac_rfl
  have hLinear : linear ≤ Z := by dsimp only [linear, Z]; omega
  have grow (n : Nat) : Z ^ n ≤ Z ^ (n + 1) := by
    have h := Nat.mul_le_mul_left (Z ^ n) (show 1 ≤ Z by omega)
    simpa only [Nat.mul_one, Nat.pow_succ] using h
  have h35 : Z ^ 3 ≤ Z ^ 5 := Nat.le_trans (grow 3) (grow 4)
  have h25 : Z ^ 2 ≤ Z ^ 5 := Nat.le_trans (grow 2) h35
  have h15 : Z ≤ Z ^ 5 := by
    simpa only [Nat.pow_one] using Nat.le_trans (grow 1) h25
  have h15' : 1 ≤ Z ^ 5 := by omega
  have hLinear5 : linear ≤ Z ^ 5 := Nat.le_trans hLinear h15
  have hEncode : D * (64 * (Q + 1) ^ 2) ≤ 64 * Z ^ 5 := by
    calc
      _ ≤ Z * (64 * Z ^ 2) := Nat.mul_le_mul hDZ
        (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hQZ 2))
      _ = 64 * Z ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      _ ≤ 64 * Z ^ 5 := Nat.mul_le_mul_left 64 h35
  have hSource : (D + 16 * M + 5) * (100 * (D + Q + M + 1) ^ 4) ≤ 1800 * Z ^ 5 := by
    calc
      _ ≤ (18 * Z) * (100 * Z ^ 4) := Nat.mul_le_mul hCount
        (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hInside 4))
      _ = 1800 * Z ^ 5 := by
        rw [show 1800 = 18 * 100 from rfl]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
  have hGraph : 35 * (Q + 1) ^ 2 ≤ 35 * Z ^ 5 :=
    Nat.mul_le_mul_left 35 (Nat.le_trans (Nat.pow_le_pow_left hQZ 2) h25)
  have hConst : 26 ≤ 26 * Z ^ 5 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 26 h15'
  have htotal : rhpBinaryWorkBound L ≤ 60000 * Z ^ 5 := by rw [hFormula]; omega
  have hZpow : Z ^ 5 = (17 * A) ^ 5 * (L + 1) ^ 5 := by
    have hz : Z = (17 * A) * (L + 1) := by dsimp only [Z, U, X]; ac_rfl
    rw [hz, Nat.mul_pow]
  simpa only [hZpow, rhpBinaryPolynomialCoefficient, A, C, Nat.mul_assoc] using htotal

theorem rhpBinaryRaw_quintic (bs : List Bool) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpBinaryExec (rhpBinaryStart bs) steps allocated d ∧
      rhpBinaryRunFor steps (rhpBinaryStart bs) = (allocated, d) ∧ rhpBinaryOutcome bs d ∧
      steps ≤ rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5 ∧
      allocated ≤ 16 * (rhpBinaryPolynomialCoefficient * (bs.length + 1) ^ 5) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBinaryInitial bs) es ∧
      r15HeapTrace_peak (rhpBinaryInitial bs) es = rhpBinaryInitial bs + allocated := by
  obtain ⟨d, steps, allocated, es, hp, hrun, hout, ht, ha, hn, hsum, hv, hpeak⟩ := rhpBinary_raw_total bs
  have hpoly := rhpBinaryWorkBound_quintic bs.length
  exact ⟨d, steps, allocated, es, hp, hrun, hout, Nat.le_trans ht hpoly,
    Nat.le_trans ha (Nat.mul_le_mul_left 16 hpoly), hn, hsum, hv, hpeak⟩

theorem rhpFixedInstalled_by_tokens (j : Nat) (s : Tree) :
    rhpFixedInstalledWorkBound j s ≤ rhpRawInstalledWorkBound (rhpSourceWire (r15HeapFixedArg j s)).length := by
  rw [rhpSourceWire_length]
  let L := (r15HeapFixedArg j s).size
  let C := rps14MultiGroupDoubleCoefficient
  change rhpFixedInstalledWorkBound j s ≤ rhpRawInstalledWorkBound L
  have hj : j ≤ L := by dsimp only [L]; simp only [r15HeapFixedArg_size]; omega
  have hs : s.size ≤ (num L).size := by
    simp only [rps14MultiGroupDouble_num_size]
    dsimp only [L]
    simp only [r15HeapFixedArg_size]
    omega
  have hR := rhpFixedReadbackWork_mono hj hs
  have hgap : j + 5 ≤ L + 3 := by dsimp only [L]; simp only [r15HeapFixedArg_size]; omega
  have hmult := Nat.mul_le_mul_left (C + 3) hgap
  have hsplit : (C + 3) * (j + 5) = (j + 3) * (C + 3) + 2 * (C + 3) := by
    have he : j + 5 = (j + 3) + 2 := by omega
    rw [he, Nat.mul_add]
    ac_rfl
  rw [hsplit] at hmult
  have hF : rhpFuelBudget C j ≤ rhpFuelRawBudget C L := by
    dsimp only [rhpFuelBudget, rhpFuelRawBudget]
    omega
  have hD : r15HeapFixedInputSize j s = r15HeapFixedCode.size + L := rfl
  dsimp only [rhpFixedInstalledWorkBound, rhpRawInstalledWorkBound, rhpRawPrepareBound]
  rw [hD]
  dsimp only [C] at hF
  omega

theorem rhpBinaryFamilyWork_by_bits (j : Nat) (s : Tree) :
    rhpBinaryFamilyWorkBound j s ≤ rhpBinaryWorkBound (rhpBinaryFamilyInput j s).length := by
  have hF := rhpFixedInstalled_by_tokens j s
  rw [rhpSourceWire_length] at hF
  have hL : (r15HeapFixedArg j s).size ≤ 2 * (r15HeapFixedArg j s).size := by omega
  have hR := rhpRawInstalledWork_mono hL
  simp only [rhpBinaryFamilyWorkBound, rhpBinaryWorkBound, rhpBinaryFamilyInput,
    rhpSourceTokensBits_length, rhpSourceWire_length]
  omega

/-- Complete same-fixed-program operational separation in the DECLARED
linked-bit input / unary-address / no-reclamation pointer model. Actual input
layout construction, fuel setup, full recursion, wire production and receiver
parsing all belong to the SAME path bounded by K*(inputBits+1)^5. Expanded
output is interpreted, not serialized. -/
theorem rhpBinary_fixed_quintic (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated, ∃ es : r15HeapTrace,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpBinaryExec (rhpBinaryStart (rhpBinaryFamilyInput j s)) steps allocated
        (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r))) ∧
      rhpBinaryRunFor steps (rhpBinaryStart (rhpBinaryFamilyInput j s)) =
        (allocated, .execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r))) ∧
      steps ≤ rhpBinaryPolynomialCoefficient * ((rhpBinaryFamilyInput j s).length + 1) ^ 5 ∧
      allocated ≤ 16 * (rhpBinaryPolynomialCoefficient * ((rhpBinaryFamilyInput j s).length + 1) ^ 5) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBinaryInitial (rhpBinaryFamilyInput j s)) es ∧
      r15HeapTrace_peak (rhpBinaryInitial (rhpBinaryFamilyInput j s)) es =
        rhpBinaryInitial (rhpBinaryFamilyInput j s) + allocated ∧
      r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
        some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, steps, allocated, es, hpipe, he, hm, hv, hwire, hlen,
    hp, hrun, ht, ha, hn, hsum, hvalid, hpeak, hdecoded, hord, hsize⟩ := rhpBinary_family_success j s
  have hpoly := Nat.le_trans (rhpBinaryFamilyWork_by_bits j s)
    (rhpBinaryWorkBound_quintic (rhpBinaryFamilyInput j s).length)
  exact ⟨n, r, out, T, N, steps, allocated, es, hpipe, he, hm, hv, hwire, hlen,
    hp, hrun, Nat.le_trans ht hpoly, Nat.le_trans ha (Nat.mul_le_mul_left 16 hpoly),
    hn, hsum, hvalid, hpeak, hdecoded, hord, hsize⟩

end Tree
end TreeCalculus
