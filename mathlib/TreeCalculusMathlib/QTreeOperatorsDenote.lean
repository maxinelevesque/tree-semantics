/-
# Actual loop-free tree-operator denotation

**`qto14Denote`** interprets every signed syntax constructor as a finite-row,
finite-column tree kernel. Tri uses separate entry and exit shape projections;
rot uses the actual shape-checked rearrangement followed by second-slot
operator action. **`qto14Denote_reverse`** identifies signed/tree-code reversal
with dagger. **`qto14Denote_root_square`** is the root-square equation through
this denotation on arbitrary-rest encoded tree basis vectors.

Not proved here. Eval and loops are absent from the syntax. Unconditional
bi-definiteness, all gate relations, classical RtcRun agreement and labelled
dilation remain separate obligations; raw guarded tri can be a contraction.
-/
import TreeCalculusMathlib.QTreeOperatorsSyntax
import TreeCalculusMathlib.QTreeOperatorsRouting
import Mathlib.Analysis.Real.Sqrt

namespace TreeCalculus
namespace Gat

open Tree

/-- The stipulated eighth root, with the positive real square root in its denominator. -/
noncomputable def qto14Omega : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℝ)

/-- Global phase acts on every tree, not only the chosen qubit ports. -/
noncomputable def qto14Phase : qto14Op := qto14Scale qto14Omega (qto14Identity Tree)

def qto14Shape : Tree → Option (Fin 3)
  | .fork .leaf _ => some 0
  | .fork (.stem _) _ => some 1
  | .fork (.fork _ _) _ => some 2
  | _ => none

noncomputable def qto14ShapeProjection (i : Fin 3) : qto14Op :=
  qto14Projection (fun x => qto14Shape x = some i)

/-- A quantum shape arm checks its shape on entry and again on exit. -/
noncomputable def qto14Guard (i : Fin 3) (K : qto14Op) : qto14Op :=
  qto14Comp (qto14ShapeProjection i) (qto14Comp K (qto14ShapeProjection i))

noncomputable def qto14Tri (A B C : qto14Op) : qto14Op :=
  qto14Add (qto14Guard 0 A) (qto14Add (qto14Guard 1 B) (qto14Guard 2 C))

/-- Rot rearranges only its actual classical input shape, before running its arm. -/
noncomputable def qto14Rot (K : qto14Op) : qto14Op :=
  qto14Comp (qto14Second K) (qto14PartialKernel qto14RotPartial)

mutual
noncomputable def qto14Denote : qto14Prog → qto14Op
  | .mk b body => if b then qto14Dagger (qto14BodyDenote body) else qto14BodyDenote body
noncomputable def qto14BodyDenote : qto14Body → qto14Op
  | .stem => qto14PartialKernel qto14StemPartial
  | .push u => qto14PartialKernel (qto14PushPartial u)
  | .seq a b => qto14Comp (qto14Denote b) (qto14Denote a)
  | .tri a b c => qto14Tri (qto14Denote a) (qto14Denote b) (qto14Denote c)
  | .rot a => qto14Rot (qto14Denote a)
  | .root => qto14Root
  | .phase => qto14Phase
end

/-- **Every signed syntax reversal denotes the actual paired kernel dagger.** -/
theorem qto14Denote_reverse (p : qto14Prog) :
    qto14Denote (qto14SyntaxReverse p) = qto14Dagger (qto14Denote p) := by
  cases p with
  | mk b body => cases b <;> simp [qto14SyntaxReverse, qto14Denote]

/-- Extended raw-tree reversal and dagger describe the same encoded program. -/
theorem qto14Denote_code_dagger (p : qto14Prog) :
    qto14Code (qto14SyntaxReverse p) = qto14Rev (qto14Code p) ∧
    qto14Denote (qto14SyntaxReverse p) = qto14Dagger (qto14Denote p) :=
  ⟨qto14Code_reverse p, qto14Denote_reverse p⟩

@[simp] theorem qto14Denote_root : qto14Denote qto14RootProg = qto14Root := rfl

@[simp] theorem qto14Denote_phase : qto14Denote qto14PhaseProg = qto14Phase := rfl

/-- **Root, its exact Delta4 reversal, and its square are actual tree denotations.** -/
theorem qto14Denote_root_square (i : Bool) (r : Tree) :
    qto14Action (qto14Denote qto14RootProg)
      (qto14Action (qto14Denote qto14RootProg) (Finsupp.single (qto14Port i r) 1)) =
      Finsupp.single (qto14Port (!i) r) 1 := qto14Root_square_basis i r

theorem qto14Denote_root_reverse :
    qto14Code (qto14SyntaxReverse qto14RootProg) = .fork (.stem (.stem (.stem .leaf))) .leaf ∧
      qto14Denote (qto14SyntaxReverse qto14RootProg) = qto14Gate qto14V.conjTranspose := by
  refine ⟨rfl, ?_⟩
  rw [qto14Denote_reverse, qto14Denote_root, qto14Root, qto14Gate_dagger]

/-- The phase rule is global on all actual tree basis vectors. -/
theorem qto14Denote_phase_basis (x : Tree) :
    qto14Action (qto14Denote qto14PhaseProg) (Finsupp.single x 1) =
      qto14Omega • Finsupp.single x 1 := by
  simp [qto14Phase, qto14Action_scale, qto14Identity_action]

end Gat
end TreeCalculus
