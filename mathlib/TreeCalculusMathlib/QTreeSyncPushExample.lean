/-
# Two active bits, nested unequal branches, and exact interference

The selector coherently controls a data operation which itself mixes the
data bit around an unequal conditional. Recombination gives the displayed
four complex amplitudes for arbitrary input. In particular |00> has four
nonzero outputs, and the mixed input |00>-|11> cancels both diagonal outputs.

Not proved here. These exact logical amplitudes and clock costs are not
physical hardware estimates or qtm14 interpreter times.
-/
import TreeCalculusMathlib.QTreeSyncPushTree

namespace TreeCalculus
namespace Gat

noncomputable section

def qspFour (a b c d : ℂ) : qspBits 2 → ℂ :=
  fun x => if x.1 then if x.2.1 then d else c else if x.2.1 then b else a

theorem qspData_matrix (a b : Bool) :
    qspDenote qspData (a, ()) (b, ()) =
      if a = b then 0 else if a then -Complex.I else Complex.I := by
  cases a <;> cases b <;> apply Complex.ext <;>
    norm_num [qspData, qspDenote, qspHead, qspMux, qtc15Sign, qspBits,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.one_apply, Matrix.conjTranspose_apply, qto14V, qto14A, qto14B,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def]

theorem qspExample_action (a b c d : ℂ) :
    (qspDenote qspExample).mulVec (qspFour a b c d) =
      qspFour ((a + Complex.I * b + Complex.I * c + d) / 2)
        ((-Complex.I * a + b - c + Complex.I * d) / 2)
        ((-Complex.I * a - b + c + Complex.I * d) / 2)
        ((a - Complex.I * b - Complex.I * c + d) / 2) := by
  -- Rewrite the whole inner matrix before expanding either basis sum.
  have hdata : qspDenote qspData =
      (fun x y => if x.1 = y.1 then 0 else if x.1 then -Complex.I else Complex.I) := by
    funext ⟨i, u⟩ ⟨j, v⟩
    cases u
    cases v
    exact qspData_matrix i j
  simp only [qspExample, qspDenote, hdata]
  funext ⟨s, t, u⟩
  cases u
  cases s <;> cases t <;>
    simp [qspHead, qspMux,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, qspBits,
      Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.conjTranspose_apply, qspFour, qto14V]
  all_goals
    apply Complex.ext <;>
      simp [qto14A, qto14B, Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im] <;> ring

theorem qspExample_power (v : qspBits 2 → ℂ) :
    ((qspStep (qspCompile qspExample) 6) ^ 6).mulVec
        (qspEmbed 2 6 ⟨0, by decide⟩ v) =
      qspEmbed 2 6 ⟨6, by decide⟩ ((qspDenote qspExample).mulVec v) :=
  qspSource_power qspExample v

theorem qspExample_clean (a b c d : ℂ) :
    (qspClean qspExample 6).mulVec (qspEmbed 2 6 ⟨0, by decide⟩ (qspFour a b c d)) =
      qspEmbed 2 6 ⟨0, by decide⟩
        (qspFour ((a + Complex.I * b + Complex.I * c + d) / 2)
          ((-Complex.I * a + b - c + Complex.I * d) / 2)
          ((-Complex.I * a - b + c + Complex.I * d) / 2)
          ((a - Complex.I * b - Complex.I * c + d) / 2)) := by
  rw [qspClean_power qspExample 6 (by decide), qspExample_action]

/-- Both source registers actually change. The input/output are not tensor products
with an unused data bit; all four coefficients below are exact amplitudes. -/
theorem qspExample_active :
    (qspDenote qspExample).mulVec (qspFour 1 0 0 0) =
      qspFour (1 / 2) (-Complex.I / 2) (-Complex.I / 2) (1 / 2) := by
  rw [qspExample_action]
  congr 1 <;> ring

/-- Cancellation in the same output basis, with arbitrary complex input allowed above. -/
theorem qspExample_interference :
    (qspDenote qspExample).mulVec (qspFour 1 0 0 (-1)) =
      qspFour 0 (-Complex.I) (-Complex.I) 0 := by
  rw [qspExample_action]
  congr 1 <;> ring

/-- Independently compile the inverse source and reuse the same clean workspace. -/
theorem qspExample_compose_reverse (v : qspBits 2 → ℂ) :
    (qspClean (qspReverse qspExample) 6 * qspClean qspExample 6).mulVec
        (qspEmbed 2 6 ⟨0, by decide⟩ v) = qspEmbed 2 6 ⟨0, by decide⟩ v := by
  rw [qspClean_compose qspExample (qspReverse qspExample) 6 (by decide)
    (by rw [qspReverse_time]; decide), qspDenote, qspDenote_reverse,
    (qspSource_unitary qspExample).1, Matrix.one_mulVec]

theorem qspExample_tree (r : Tree) (a b c d : ℂ) :
    qto14Action (qto14Denote (qspTreeSource qspExample))
        (qspTreeVector 2 r (qspFour a b c d)) =
      qspTreeVector 2 r
        (qspFour ((a + Complex.I * b + Complex.I * c + d) / 2)
          ((-Complex.I * a + b - c + Complex.I * d) / 2)
          ((-Complex.I * a - b + c + Complex.I * d) / 2)
          ((a - Complex.I * b - Complex.I * c + d) / 2)) := by
  rw [qspTreeSource_vector, qspExample_action]

theorem qspExample_resources :
    qspTime qspExample = 6 ∧ Fintype.card (qspRegister qspExample) = 28 ∧
      qspCleanTicks qspExample = 12 ∧
      (∀ s : qspRegister qspExample, (qspRegisterCode qspExample s).size ≤ 17) ∧
      (qspScheduleCode (qspCompile qspExample)).size ≤ 241 := by
  refine ⟨rfl, ?_, rfl, qspRegister_bound qspExample, qspCompiled_storage qspExample⟩
  change Fintype.card (Fin 7 × qspBits 2) = 28
  simp

theorem qspSkip_zero (n T : Nat) (v : qspBits n → ℂ) :
    (qspClean (.skip : qspSource n) T).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨0, by omega⟩ v := by
  simpa [qspTime, qspDenote] using qspClean_power (.skip : qspSource n) T (by simp [qspTime]) v

end
end Gat
end TreeCalculus
