/-
# Local source residual conservation at root and phase

**qtm14RootValue_port** identifies the machine's actual bit trees with the
operator ports. **qtm14Root_residual** conserves the source residual across
both root branches with the exact V/V-dagger coefficients.
**qtm14Phase_residual** gives global omega/conjugate-omega conservation.

Not proved here. These are local source equations; the finite actual matrix
columns and the synchronized run-tree induction remain separate obligations.
-/
import TreeCalculusMathlib.QTreeMachineSourcePreserve
import TreeCalculusMathlib.QTreeMachinePhase

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

theorem qtm14RootValue_port (i : Bool) (r : Tree) : qtm14RootValue i r = qto14Port i r := by
  cases i <;> rfl

theorem qtm14Exec_root_column (b i : Bool) (r : Tree) :
    (qtm14ExecDenote b qtm14TRoot.prog).column (qtm14RootValue i r) =
      (if b then qto14V.conjTranspose else qto14V) false i • Finsupp.single (qtm14RootValue false r) 1 +
      (if b then qto14V.conjTranspose else qto14V) true i • Finsupp.single (qtm14RootValue true r) 1 := by
  cases b with
  | false =>
    simpa [qtm14ExecDenote, qtm14TRoot, qtm14TimedBody, qto14Denote, qto14BodyDenote,
      qto14Root, qtm14RootValue_port] using qto14Gate_basis qto14V i r
  | true =>
    simpa [qtm14ExecDenote, qtm14TRoot, qtm14TimedBody, qto14Denote, qto14BodyDenote,
      qto14Root, qto14Gate_dagger, qtm14RootValue_port] using qto14Gate_basis qto14V.conjTranspose i r

theorem qtm14Root_residual (b i : Bool) (r : Tree) (k : qtm14QContext b qtm14TRoot) :
    qtm14QState_outcome (qtm14QCall b _ k (qtm14RootValue i r)) =
      (if b then qto14V.conjTranspose else qto14V) false i •
        qtm14QState_outcome (qtm14QDone b _ k (qtm14RootValue false r)) +
      (if b then qto14V.conjTranspose else qto14V) true i •
        qtm14QState_outcome (qtm14QDone b _ k (qtm14RootValue true r)) := by
  rw [qtm14QOutcome_call, qtm14Exec_root_column]
  simp only [map_add, map_smul, qtm14QOutcome_done, qto14Action_single, one_smul]

theorem qtm14Exec_phase_column (b : Bool) (v : Tree) :
    (qtm14ExecDenote b qtm14TPhase.prog).column v =
      (if b then star qto14Omega else qto14Omega) • Finsupp.single v 1 := by
  cases b <;> simp [qtm14ExecDenote, qtm14TPhase, qtm14TimedBody, qto14Denote,
    qto14BodyDenote, qto14Phase, qto14Scale, qto14Identity, qto14Dagger,
    qto14PartialKernel, qto14PartialColumn, qto14IdentityPartial, qto14Partial_equiv]

theorem qtm14Phase_residual (b : Bool) (v : Tree) (k : qtm14QContext b qtm14TPhase) :
    qtm14QState_outcome (qtm14QCall b _ k v) =
      (if b then star qto14Omega else qto14Omega) • qtm14QState_outcome (qtm14QDone b _ k v) := by
  rw [qtm14QOutcome_call, qtm14Exec_phase_column]
  simp only [map_smul, qtm14QOutcome_done, qto14Action_single, one_smul]

end Gat
end TreeCalculus
