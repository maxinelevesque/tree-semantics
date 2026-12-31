/-
# Independently checkable source clocks for synchronization

**qtm14Clock**, **qtm14BodyClock** count the actual control transitions:
primitive 1, rot 2+arm, seq 3+both arms, tri 2+one common arm time, and
negative polarity 2+body. **qtm14Clock_rootRoot** is an equal-time coherent
root sequence; **qtm14MachineCode_reverse** connects the exact machine and
source extended reversals.

Not proved here. A clock is a syntactic synchronization certificate, not a
proof of bounded execution or amplitude agreement. Unequal tri arm times
are not padded by taking a maximum; no unbounded halting claim is made.
-/
import TreeCalculusMathlib.QTreeOperatorsSyntax
import TreeCalculus.QTreeMachineState

namespace TreeCalculus
namespace Gat

mutual
inductive qtm14Clock : qto14Prog → Nat → Prop where
  | forward {body t} : qtm14BodyClock body t → qtm14Clock (.mk false body) t
  | backward {body t} : qtm14BodyClock body t → qtm14Clock (.mk true body) (t + 2)
inductive qtm14BodyClock : qto14Body → Nat → Prop where
  | stem : qtm14BodyClock .stem 1
  | push (u) : qtm14BodyClock (.push u) 1
  | root : qtm14BodyClock .root 1
  | phase : qtm14BodyClock .phase 1
  | rot {p t} : qtm14Clock p t → qtm14BodyClock (.rot p) (t + 2)
  | seq {a b t u} : qtm14Clock a t → qtm14Clock b u → qtm14BodyClock (.seq a b) (t + u + 3)
  | tri {a b c t} : qtm14Clock a t → qtm14Clock b t → qtm14Clock c t →
      qtm14BodyClock (.tri a b c) (t + 2)
end

theorem qtm14Clock_root : qtm14Clock qto14RootProg 1 := .forward .root

theorem qtm14Clock_phase : qtm14Clock qto14PhaseProg 1 := .forward .phase

theorem qtm14Clock_rootReverse : qtm14Clock (qto14SyntaxReverse qto14RootProg) 3 :=
  .backward .root

theorem qtm14Clock_rootRoot : qtm14Clock (qto14SeqProg qto14RootProg qto14RootProg) 5 :=
  .forward (.seq qtm14Clock_root qtm14Clock_root)

theorem qtm14Clock_phasePhase : qtm14Clock (qto14SeqProg qto14PhaseProg qto14PhaseProg) 5 :=
  .forward (.seq qtm14Clock_phase qtm14Clock_phase)

theorem qtm14MachineCode_reverse (p : qto14Prog) :
    qtm14Rev (qto14Code p) = qto14Code (qto14SyntaxReverse p) := by
  change qto14Rev (qto14Code p) = _
  exact (qto14Code_reverse p).symm

end Gat
end TreeCalculus
