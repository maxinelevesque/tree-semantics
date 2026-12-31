/-
# A classical source bit flip and the source root-square equation

**`qto14FlipProg_run`** gives successful existing `RtcRun` derivations for
an explicit eval-free classical program that swaps the original FLL/SSL
ports, uniformly in their arbitrary rest tree. **`qto14Classical_flip_basis`**
transports those runs through the actual operator denotation.
**`qto14Source_root_square_is_flip`** equates two source root steps with
that classical source bit flip on the same tree basis.

Not proved here. The comparison is stated on the exact encoded qubit
ports; it does not identify arbitrary malformed source inputs with qubits.
-/
import TreeCalculusMathlib.QTreeOperatorsSourceGates

namespace TreeCalculus
namespace Gat

open Tree RevTC

def qto14PopProg (u : Tree) : qto14Prog := qto14SyntaxReverse (qto14PushProg u)

def qto14FlipOnProg (a : qto14Prog) : qto14Prog :=
  qto14SeqProg (qto14PushProg .leaf)
    (qto14RotProg (qto14SeqProg (qto14PopProg .leaf) a))

def qto14SwapProg : qto14Prog := qto14FlipOnProg qto14IdProg

def qto14OnProg (a b : qto14Prog) : qto14Prog :=
  qto14SeqProg (qto14FlipOnProg a) (qto14FlipOnProg b)

def qto14FailProg : qto14Prog :=
  qto14SeqProg (qto14PushProg .leaf) (qto14PopProg (.stem .leaf))

/-- The selected entry arm preserves its old bit and records the new bit on the rest. -/
def qto14FlipEntryProg : qto14Prog := qto14TriProg qto14FailProg
  (qto14OnProg qto14IdProg (qto14PushProg (qto14Bit false)))
  (qto14OnProg qto14IdProg (qto14PushProg (qto14Bit true)))

/-- Rotate twice and swap the second pair: `(old,(new,r)) ↦ (new,(old,r))`. -/
def qto14FlipRouteProg : qto14Prog :=
  qto14SeqProg (qto14RotProg qto14IdProg)
    (qto14SeqProg (qto14RotProg qto14IdProg) (qto14OnProg qto14IdProg qto14SwapProg))

/-- Exit checks erase the exact old bit rather than forgetting its shape data. -/
def qto14FlipExitProg : qto14Prog := qto14TriProg qto14FailProg
  (qto14OnProg qto14IdProg (qto14PopProg (qto14Bit false)))
  (qto14OnProg qto14IdProg (qto14PopProg (qto14Bit true)))

def qto14FlipProg : qto14Prog :=
  qto14SeqProg qto14FlipEntryProg (qto14SeqProg qto14FlipRouteProg qto14FlipExitProg)

theorem qto14FlipProg_classical : qto14Classical qto14FlipProg := by
  simp [qto14FlipProg, qto14FlipEntryProg, qto14FlipRouteProg, qto14FlipExitProg,
    qto14FailProg, qto14OnProg, qto14SwapProg, qto14FlipOnProg, qto14PopProg,
    qto14IdProg, qto14SeqProg, qto14TriProg, qto14RotProg, qto14PushProg,
    qto14StemProg, qto14SyntaxReverse, qto14Classical, qto14ClassicalBody]

/-- The finite classical routing computation uses the whole source tree, not a host gate. -/
theorem qto14FlipProg_forward (i : Bool) (r : Tree) :
    (qto14ClassicalPartial qto14FlipProg).forward (qto14Port i r) =
      some (qto14Port (!i) r) := by
  cases i <;> rfl

/-- **A real eval-free classical program swaps the two original tree ports.** -/
theorem qto14FlipProg_run (i : Bool) (r : Tree) :
    RtcRun (qto14Code qto14FlipProg) (qto14Port i r) (qto14Port (!i) r) :=
  (qto14Classical_run qto14FlipProg qto14FlipProg_classical _ _).mpr
    (qto14FlipProg_forward i r)

theorem qto14Classical_flip_basis (i : Bool) (r : Tree) :
    qto14Action (qto14Denote qto14FlipProg) (Finsupp.single (qto14Port i r) 1) =
      Finsupp.single (qto14Port (!i) r) 1 :=
  qto14Classical_basis qto14FlipProg qto14FlipProg_classical (qto14FlipProg_run i r)

/-- **The quantum root-square equation is equality with an actual classical source flip.** -/
theorem qto14Source_root_square_is_flip (i : Bool) (r : Tree) :
    qto14Action (qto14Denote (qto14SeqProg qto14RootProg qto14RootProg))
        (Finsupp.single (qto14Port i r) 1) =
      qto14Action (qto14Denote qto14FlipProg) (Finsupp.single (qto14Port i r) 1) := by
  rw [qto14Denote_seq, qto14Denote_root, qto14Action_comp, LinearMap.comp_apply,
    qto14Root_square_basis, qto14Classical_flip_basis]

end Gat
end TreeCalculus
