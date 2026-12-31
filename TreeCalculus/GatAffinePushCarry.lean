/-
# Return the computed witness and the result of using it

F33 in this separate program calls the solver once. The fork immediately
inside the successful case retains both fields of the solver response.
The other branch of that fork runs the original test or verification code
on those fields. Only the interpreted tests debit F. The outer EvalC count
also includes solving, dispatch, verification and construction of the pair.
-/
import TreeCalculus.GatAffinePushDriveSize

namespace TreeCalculus
namespace Gat

def r15APCarryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 31 (.var 0)) .leaf .leaf
      (.fork (.fork (.var 1) (.var 0))
        (.case (.var 1)
          (.fork .leaf (.call 19 (.fork (.var 3) (.fork (.var 2) (.var 0)))))
          (.fork (.stem .leaf) (.call 17 (.fork (.var 3) (.fork (.var 2) (.var 1)))))
          .leaf)))

def r15APCarryQ : List Tree.FO := r15APSolverQ ++ [r15APCarryF]
def r15APCarryProg : List Tree.FO := garProg ++ r15APCarryQ
def r15APCarry : Tree := Tree.fxEntry r15APCarryProg 33

/-- Recount the two branches with the extra output constructors. The slack
in the original bound suffices without assuming equality of step counts. -/
theorem r15APCarry_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ N, Tree.EvalC r15APCarry (.fork (Tree.num F) (r15APInstance G b))
      (.fork (r15APRawCode (r15AffinePushSolveRaw G b)) (r15APDriveOut G b F)) (N + 18) ∧ N ≤ r15APCDriveB G b := by
  have HV := (show r15APVHyp r15APCarryQ from
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have HS := r15APSolverQ_hyp [r15APCarryF]
  obtain ⟨k1, N1, h1, hN1⟩ := r15APCSolve_run r15APCarryQ HS G b
  have hB : r15APCDriveB G b = r15APCSolveB n m + (m + 1) * r15APTestStep n + 3000 * (3 * n + 1) +
      r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n + 20000 := rfl
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    have hraw := r15APSolveRaw_table G b x hd
    rw [hraw] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCRealize_run r15APCarryQ HV rfl G b x F
    have hout : r15APDriveOut G b F = .fork .leaf
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)) := by
      simp only [r15APDriveOut, hd]
    rw [hraw, hout]
    have hrun : Tree.gcRunC r15APCarryProg [.fork (Tree.num F) (r15APInstance G b)] r15APCarryF
        (.fork (.fork .leaf (r15APTableCode (Array.ofFn x)))
          (.fork .leaf
            (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))))
        _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl)
        (.fork (.fork (.var rfl) (.var rfl)) (garCVL rfl
          (.fork .leaf (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl h2)))))
    exact ⟨_, gcEntry_sim (show r15APCarryProg[33]? = some r15APCarryF from rfl) hrun, by omega⟩
  | oddCycle r p =>
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf)
          (.fork (Tree.num r.val) (r15APList ((r15AffinePushErase p).map r15APStepCode))) := by
      simp only [r15AffinePushSolveRaw, hd, r15APRawCode]
    obtain ⟨k2, N2, h2, hN2⟩ := r15APChkRaw_run r15APCarryQ HV (r15APInstance G b)
      (r15APRawCode (r15AffinePushSolveRaw G b)) n (r15APEndpointBound_instance G b)
    rw [r15APChkRawT_code, r15AffinePushSolveRaw_checked] at h2
    rw [hraw] at h1 h2
    have hout : r15APDriveOut G b F = .fork (.stem .leaf) Tree.tt := by
      simp only [r15APDriveOut, hd]
    rw [hraw, hout]
    have hrun : Tree.gcRunC r15APCarryProg [.fork (Tree.num F) (r15APInstance G b)] r15APCarryF
        (.fork (.fork (.stem .leaf)
          (.fork (Tree.num r.val) (r15APList ((r15AffinePushErase p).map r15APStepCode))))
          (.fork (.stem .leaf) Tree.tt)) _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl)
        (.fork (.fork (.var rfl) (.var rfl)) (garCVS rfl
          (.fork (.stem .leaf) (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) HV.chkRaw h2)))))
    exact ⟨_, gcEntry_sim (show r15APCarryProg[33]? = some r15APCarryF from rfl) hrun, by omega⟩

/-- Every allowance returns a sound, checker-accepted witness alongside the
ordinary driver result. The count and both fields belong to this one run. -/
theorem r15APCarry_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ raw out c, Tree.EvalC r15APCarry (.fork (Tree.num F) (r15APInstance G b))
        (.fork (r15APRawCode raw) out) c ∧
      c ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) ∧
      (∀ {r' c'}, Tree.EvalC r15APCarry (.fork (Tree.num F) (r15APInstance G b)) r' c' →
        r' = .fork (r15APRawCode raw) out ∧ c' = c) ∧
      raw = r15AffinePushSolveRaw G b ∧ r15AffinePushCheckRaw G b raw = true ∧
      r15AffinePushRawSound G b raw ∧ out = r15APDriveOut G b F ∧
      ((∃ y, out = .fork .leaf y) ↔ r15AffineClass G b = r15AffineClass G (r15AffineZero m)) := by
  obtain ⟨N, h, hb⟩ := r15APCarry_bound G b F
  have hc := r15AffinePushSolveRaw_checked G b
  exact ⟨r15AffinePushSolveRaw G b, _, N + 18, h,
    Nat.le_trans (Nat.add_le_add_right hb 18) (r15APCDriveB_le_size G b),
    fun h' => h'.det h, rfl, hc, r15AffinePushCheckRaw_sound G b _ hc, rfl,
    r15APDrive_class G b F⟩

/-- A compatible instance returns its computed assignment even when the
allowance cannot cover the tests. The successful debit is exact. -/
theorem r15APCarry_assignment {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (hz : r15AffineClass G b = r15AffineClass G (r15AffineZero m)) :
    ∃ x c, r15AffinePushDecide G b = .assignment x ∧ r15AffineCompatible G b x ∧
      Tree.EvalC r15APCarry (.fork (Tree.num F) (r15APInstance G b))
        (.fork (.fork .leaf (r15APTableCode (Array.ofFn x)))
          (.fork .leaf (if r15APTotalCost G b x ≤ F then
            .stem (Tree.num (F - r15APTotalCost G b x)) else .leaf))) c ∧
      c ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) := by
  obtain ⟨x, hd⟩ := (r15AffinePushDecide_class_iff G b).mp hz
  have hx := r15AffinePushDecide_correct G b
  rw [hd] at hx
  obtain ⟨N, h, hb⟩ := r15APCarry_bound G b F
  rw [r15APSolveRaw_table G b x hd] at h
  refine ⟨x, _, hd, hx, ?_, Nat.le_trans (Nat.add_le_add_right hb 18) (r15APCDriveB_le_size G b)⟩
  by_cases hf : r15APTotalCost G b x ≤ F
  · rw [r15APDrive_success G b x hd F hf] at h
    rw [ite_eq_left hf]
    exact h
  · simp only [r15APDriveOut, hd] at h
    rw [r15APDebit_under _ F (Nat.lt_of_not_ge hf)] at h
    rw [ite_eq_right hf]
    exact h

/-- The obstructed run retains the odd walk that passed its in-run check. -/
theorem r15APCarry_obstructed {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (hno : ¬ ∃ x, r15AffineCompatible G b x) :
    ∃ start path c, r15AffinePushCheckRaw G b (.oddWalk start path) = true ∧
      Tree.EvalC r15APCarry (.fork (Tree.num F) (r15APInstance G b))
        (.fork (r15APRawCode (.oddWalk start path)) (.fork (.stem .leaf) Tree.tt)) c ∧
      c ≤ r15APCDriveSizeB (r15APSize (r15APInstance G b)) := by
  obtain ⟨N, h, hb⟩ := r15APCarry_bound G b F
  rw [r15APDrive_obstructed G b hno F] at h
  have hc := r15AffinePushSolveRaw_checked G b
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    have hx := r15AffinePushDecide_correct G b
    rw [hd] at hx
    exact (hno ⟨x, hx⟩).elim
  | oddCycle r p =>
    simp only [r15AffinePushSolveRaw, hd] at hc h
    exact ⟨r, r15AffinePushErase p, _, hc, h,
      Nat.le_trans (Nat.add_le_add_right hb 18) (r15APCDriveB_le_size G b)⟩

end Gat
end TreeCalculus
