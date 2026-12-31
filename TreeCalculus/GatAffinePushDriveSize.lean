/-
# Driver and admitted update costs from the serialized instance

The driver bound previously mentioned the solver's intermediate certificate.
Apply the reviewed witness estimate to that very certificate. The independent
allowance F is an input to the test debit. These bounds concern EvalC in the
shared-tree model, with no charge for physically copying the unary input.
-/
import TreeCalculus.GatAffinePushUpdateCompose
import TreeCalculus.GatAffinePushRecordSolverSize

namespace TreeCalculus
namespace Gat

theorem r15APCSolveB_mono {n m s : Nat} (hn : n ≤ s) (hm : m ≤ s) :
    r15APCSolveB n m ≤ r15APCSolveB s s := by
  have hnext : r15APCNextB n ≤ r15APCNextB s := by unfold r15APCNextB; omega
  have hpar : r15APCParB m ≤ r15APCParB s := by unfold r15APCParB; omega
  have hsat : r15APCSatB n m ≤ r15APCSatB s s := by
    have := Nat.mul_le_mul hm hnext
    unfold r15APCSatB
    omega
  have hnp := Nat.mul_le_mul hn hpar
  have hdef : r15APCDefectB n m ≤ r15APCDefectB s s := by unfold r15APCDefectB; omega
  have htab : r15APCTableB n m ≤ r15APCTableB s s := by unfold r15APCTableB; omega
  have h1 := Nat.mul_le_mul hn hsat
  have h2 := Nat.mul_le_mul hm hdef
  have h3 := Nat.mul_le_mul hn htab
  unfold r15APCSolveB
  omega

theorem r15APCTestWork_mono {n m s : Nat} (hn : n ≤ s) (hm : m ≤ s) :
    (m + 1) * r15APTestStep n ≤ (s + 1) * r15APTestStep s := by
  apply Nat.mul_le_mul (Nat.succ_le_succ hm)
  unfold r15APTestStep
  omega

def r15APCDriveSizeB (s : Nat) : Nat :=
  r15APCSolveB s s + (s + 1) * r15APTestStep s + 3000 * (3 * s + 1) +
    r15APSZVerB s + 20000 + 18

theorem r15APCDriveB_le_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APCDriveB G b + 18 ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) := by
  obtain ⟨hn, hm⟩ := r15APSZ_dims G b
  have hn' : n ≤ r15APSize (r15APInstance G b) := by omega
  have hs := r15APCSolveB_mono hn' hm
  have ht := r15APCTestWork_mono hn' hm
  have hv := r15APSZ_rawBound G b
  have hr := Nat.mul_le_mul_left (r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)))
    (show 3000 * n + 30000 ≤ 3000 * r15APSize (r15APInstance G b) + 30000 by omega)
  unfold r15APCDriveB r15APCDriveSizeB
  unfold r15APRawBound at hv ⊢
  omega

/-- Every allowance gives a unique run and the correct class tag.
The assignment tag alone does not imply enough allowance for all tests. -/
theorem r15APCDrive_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ r steps, Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b)) r steps ∧
      steps ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) ∧
      (∀ {r' c'}, Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b)) r' c' →
        r' = r ∧ c' = steps) ∧
      r = r15APDriveOut G b F ∧
      ((∃ y, r = .fork .leaf y) ↔ r15AffineClass G b = r15AffineClass G (r15AffineZero m)) := by
  obtain ⟨N, h, hb⟩ := r15APCDrive_bound G b F
  exact ⟨_, N + 18, h, Nat.le_trans (Nat.add_le_add_right hb 18) (r15APCDriveB_le_size G b),
    fun h' => h'.det h, rfl, r15APDrive_class G b F⟩

/-- The same size parameter bounds every admitted edge and supplied table.
The result uses the offset after the toggle and only the leftover allowance. -/
theorem r15APUpdater_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) (F : Nat) (hF : r15APPolicy ≤ F) (x : r15AffineAssignment n) :
    let s := r15APSize (r15APInstance G b)
    ∃ steps, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x)))
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy))) steps ∧
      steps ≤ r15APUpdaterB s s s + 18 := by
  obtain ⟨N, h, hb⟩ := r15APUpdater_bound G b e F hF x
  obtain ⟨hn, hm⟩ := r15APSZ_dims G b
  have ht := r15APCTestWork_mono (n := n) (by omega) hm
  have he := e.isLt
  refine ⟨N + 18, h, ?_⟩
  unfold r15APUpdaterB r15APUpdateB at hb ⊢
  omega

end Gat
end TreeCalculus
