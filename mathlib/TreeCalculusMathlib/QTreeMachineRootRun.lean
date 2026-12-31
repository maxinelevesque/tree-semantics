/-
# A concrete root-root sequence under the actual advancing quantum matrix

**qtm14RootRootExecution** is an explicit six-step internal execution tree,
including both genuine superposition branches at each root. Its complete
register fits in 64 nodes on the leaf rest input. **qtm14RootRoot_seven**
proves the actual finite machine with bound 64 and parking budget 8 executes
root;root in seven steps and returns the opposite encoded bit.

Not proved here. This concrete synchronized witness does not assert that
an unequal-time tri can be padded by a maximum clock, or establish an
unbounded halting-probability construction.
-/
import TreeCalculusMathlib.QTreeMachineEntryPower

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

def qtm14TRootRoot : qtm14TimedProg := qtm14TimedSeq qtm14TRoot qtm14TRoot

def qtm14RootRootLast (i : Bool) (r : Tree) :
    qtm14RunTree (qtm14QDone false qtm14TRoot
      (.seqB false qtm14TRoot qtm14TRoot (.done qtm14TRootRoot)) (qtm14RootValue i r)) 2 :=
  .plain (.seqDoneF qtm14TRoot qtm14TRoot (qtm14RootValue i r) (.done qtm14TRootRoot))
    (by qtm14_plain) (.returned qtm14TRootRoot (qtm14RootValue i r))

def qtm14RootRootMiddle (i : Bool) (r : Tree) :
    qtm14RunTree (qtm14QDone false qtm14TRoot
      (.seqA false qtm14TRoot qtm14TRoot (.done qtm14TRootRoot)) (qtm14RootValue i r)) 4 :=
  .plain (.seqMidF qtm14TRoot qtm14TRoot (qtm14RootValue i r) (.done qtm14TRootRoot)) (by qtm14_plain)
    (.root false i r (.seqB false qtm14TRoot qtm14TRoot (.done qtm14TRootRoot))
      (qtm14RootRootLast false r) (qtm14RootRootLast true r))

def qtm14RootRootExecution (i : Bool) (r : Tree) :
    qtm14RunTree (qtm14QCall false qtm14TRootRoot (.done qtm14TRootRoot) (qtm14RootValue i r)) 6 :=
  .plain (.seqF qtm14TRoot qtm14TRoot (qtm14RootValue i r) (.done qtm14TRootRoot)) (by qtm14_plain)
    (.root false i r (.seqA false qtm14TRoot qtm14TRoot (.done qtm14TRootRoot))
      (qtm14RootRootMiddle false r) (qtm14RootRootMiddle true r))

theorem qtm14RootRoot_bound (i : Bool) :
    qtm14RunTree_bound (qtm14RootRootExecution i .leaf) ≤ 64 := by cases i <;> decide

theorem qtm14RootRoot_entry_bound (i : Bool) :
    qtm14QBound 64 (.entry (qto14Code qtm14TRootRoot.prog) (qtm14RootValue i .leaf)) := by
  cases i <;> decide

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14RootRunIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14RootRoot_denote (i : Bool) (r : Tree) :
    (qto14Denote qtm14TRootRoot.prog).column (qtm14RootValue i r) =
      Finsupp.single (qtm14RootValue (!i) r) 1 := by
  have h := qto14Denote_root_square i r
  simpa only [qtm14TRootRoot, qtm14TimedSeq, qtm14TRoot, qtm14TimedBody,
    qto14SeqProg, qto14RootProg, qto14Denote, qto14BodyDenote, qto14Comp,
    qto14Action_single, one_smul, qtm14RootValue_port, Bool.false_eq_true, ite_false] using h

theorem qtm14RootRoot_seven (i : Bool) :
    qtm14ReturnProjection 64 8 (qtm14Rev (qto14Code qtm14TRootRoot.prog))
      (((qtm14QuantumStep 64 8 (by decide)) ^ 7).mulVec
        (Pi.single (.run ⟨.entry (qto14Code qtm14TRootRoot.prog) (qtm14RootValue i .leaf),
          qtm14RootRoot_entry_bound i⟩) 1)) = Finsupp.single (qtm14RootValue (!i) .leaf) 1 :=
  (qtm14EntryRun_power qtm14TRootRoot (qtm14RootValue i .leaf) 6
    (qtm14RootRootExecution i .leaf) 64 8 (qtm14RootRoot_bound i)
    (qtm14RootRoot_entry_bound i) (by decide) (by decide)).trans (qtm14RootRoot_denote i .leaf)

end

end Gat
end TreeCalculus
