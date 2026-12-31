/-
# Solve, then realize or verify, in one compiled execution

`r15APDriver` (entry 33) takes `fork ⌜F⌝ instance`. It runs the encoded
all-component solver on the instance bytes. If the answer is a table it runs
the realization driver on the SAME instance and the SAME returned table, so
every actual generated edge test is executed through the budgeted interpreter
against the one allowance `F`; the output is `fork leaf result`. If the answer
is an odd walk it runs the compiled verifier on the same instance and answer;
the output is `fork (stem leaf) tt`. Solver work, test execution and checking
are all inside this single `Tree.EvalC` run.

Not proved here: a closed-form polynomial bound for the solver portion (the
verifier and realization portions have explicit bounds in their modules), and
any private/distributed realization. The controller sees the whole public
instance and answer.
-/
import TreeCalculus.GatAffinePushSolver

namespace TreeCalculus
namespace Gat

/-- F33: on `fork ⌜F⌝ inst`, solve; realize a table or verify a walk. -/
def r15APDriveF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 31 (.var 0)) .leaf .leaf
      (.case (.var 1)
        (.fork .leaf (.call 19 (.fork (.var 3) (.fork (.var 2) (.var 0)))))
        (.fork (.stem .leaf) (.call 17 (.fork (.var 3) (.fork (.var 2) (.var 1)))))
        .leaf))

def r15APFullQ : List Tree.FO := r15APSolverQ ++ [r15APDriveF]

def r15APFullProg : List Tree.FO := garProg ++ r15APFullQ

/-- The actual composed driver tree. -/
def r15APDriver : Tree := Tree.fxEntry r15APFullProg 33

theorem r15APFullQ_V : r15APVHyp r15APFullQ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APFullQ_S : r15APSHyp r15APFullQ := r15APSolverQ_hyp _

/-- The realization run inside any program extending the driver layout. -/
theorem r15APRealize_gc (Q : List Tree.FO) (H : r15APVHyp Q)
    (h18 : (garProg ++ Q)[18]? = some r15APTestsF) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) (F : Nat) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x)))]
      r15APRealizeF
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))
      k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APLenOk_run Q H.lenOk (r15APTableCode (Array.ofFn x)) (Tree.num n)
  rw [r15APLenOkT_tableFn] at h1
  obtain ⟨k2, N2, h2, _⟩ := r15APTests_run Q H.nth h18 x (List.ofFn (r15APTriple G b)) F
  rw [r15APEdgeList_triples] at h2
  exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.lenOk (.fork (.var rfl) (.var rfl))
      (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) h18 h2)))))

/-- The specified output of the composed run. -/
def r15APDriveOut {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) : Tree :=
  match r15AffinePushDecide G b with
  | .assignment x =>
      .fork .leaf
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))
  | .oddCycle _ _ => .fork (.stem .leaf) Tree.tt

/-- One EvalC execution of the driver tree: encoded solving followed by actual
test realization of the returned table, or compiled verification of the
returned odd walk, on the same instance bytes. -/
theorem r15APDrive_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ N, Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b))
      (r15APDriveOut G b F) (N + 18) := by
  have HV := r15APFullQ_V
  have HS := r15APFullQ_S
  obtain ⟨k1, N1, h1⟩ := r15APSolve_run r15APFullQ HS G b
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    rw [r15APSolveRaw_table G b x hd] at h1
    obtain ⟨k2, N2, h2⟩ := r15APRealize_gc r15APFullQ HV rfl G b x F
    have hout : r15APDriveOut G b F = .fork .leaf
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)) := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    have hrun : Tree.gcRunC r15APFullProg [.fork (Tree.num F) (r15APInstance G b)] r15APDriveF
        (.fork .leaf
          (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)))
        _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl) (garCVL rfl
        (.fork .leaf (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl h2))))
    exact ⟨_, gcEntry_sim (show r15APFullProg[33]? = some r15APDriveF from rfl) hrun⟩
  | oddCycle r p =>
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf) (.fork (Tree.num r.val) (r15APList ((r15AffinePushErase p).map r15APStepCode))) := by
      simp only [r15AffinePushSolveRaw, hd, r15APRawCode]
    obtain ⟨k2, N2, h2, _⟩ := r15APChkRaw_run r15APFullQ HV (r15APInstance G b)
      (r15APRawCode (r15AffinePushSolveRaw G b)) n (r15APEndpointBound_instance G b)
    rw [r15APChkRawT_code, r15AffinePushSolveRaw_checked] at h2
    rw [hraw] at h1 h2
    have hout : r15APDriveOut G b F = .fork (.stem .leaf) Tree.tt := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    have hrun : Tree.gcRunC r15APFullProg [.fork (Tree.num F) (r15APInstance G b)] r15APDriveF
        (.fork (.stem .leaf) Tree.tt) _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl) (garCVS rfl
        (.fork (.stem .leaf) (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) HV.chkRaw h2))))
    exact ⟨_, gcEntry_sim (show r15APFullProg[33]? = some r15APDriveF from rfl) hrun⟩

/-- A compatible instance, funded at the total test cost of the computed
table, ends with the exact remaining allowance. -/
theorem r15APDrive_success {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (hd : r15AffinePushDecide G b = .assignment x) (F : Nat)
    (hF : r15APTotalCost G b x ≤ F) :
    r15APDriveOut G b F = .fork .leaf (.stem (Tree.num (F - r15APTotalCost G b x))) := by
  have hc := r15AffinePushDecide_correct G b
  rw [hd] at hc
  simp only [r15APDriveOut, hd]
  rw [r15APDebit_success _ F ((r15APOutcomes_ok_iff G b x).2 hc) hF]
  rfl

/-- An obstructed instance ends with its odd walk accepted, at every allowance. -/
theorem r15APDrive_obstructed {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (hno : ¬ ∃ x, r15AffineCompatible G b x) (F : Nat) :
    r15APDriveOut G b F = .fork (.stem .leaf) Tree.tt := by
  have hc := r15AffinePushDecide_correct G b
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    rw [hd] at hc
    exact False.elim (hno ⟨x, hc⟩)
  | oddCycle r p => simp only [r15APDriveOut, hd]

/-- The composed run decides the instance class from its first output tag. -/
theorem r15APDrive_class {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    (∃ y, r15APDriveOut G b F = .fork .leaf y) ↔
      r15AffineClass G b = r15AffineClass G (r15AffineZero m) := by
  rw [r15AffinePushDecide_class_iff]
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    have hout : r15APDriveOut G b F = .fork .leaf
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)) := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | oddCycle r p =>
    have hout : r15APDriveOut G b F = .fork (.stem .leaf) Tree.tt := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    constructor
    · rintro ⟨y, hy⟩
      cases hy
    · rintro ⟨x, hx⟩
      cases hx

end Gat
end TreeCalculus
