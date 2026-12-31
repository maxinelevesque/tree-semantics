/-
# The compiled source fragment is an actual existing tree source fragment

Sign phases are four existing omega-phase instructions (or the existing
identity). Conditional words become actual shape-preserving qto14TriProg
sources. The port theorem relates their imported qto14Denote to the
independently defined qtc15Denote; it is not a newly stipulated look-alike
tree semantics. The clean compiled execution therefore realizes that tree
source on arbitrary coherent superpositions of the two original ports.

Not proved here. The new clock's instruction cost is not the number of
round-14 interpreter ticks of this expanded tree source. The remainder tree
is fixed and read-only in this theorem; a register for coherently varying
remainders, general tri arms, contractions, eval and loops is not provided.
-/
import TreeCalculusMathlib.QTreeSync15Power
import TreeCalculusMathlib.QTreeOperatorsSourceGates

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

theorem qtc15Omega_four : qto14Omega ^ 4 = -1 := by
  calc
    qto14Omega ^ 4 = (qto14Omega ^ 2) ^ 2 := by ring
    _ = -1 := by rw [qto14Omega_square]; norm_num

def qtc15SignSource (b : Bool) : qto14Prog :=
  if b then qto14PhasePowerProg 4 else qto14IdProg

def qtc15WordSource : List Bool → qto14Prog
  | [] => qto14IdProg
  | b :: bs => qto14SeqProg (qtc15SignSource b) (qtc15WordSource bs)

def qtc15TreeSource : qtc15Source → qto14Prog
  | .skip => qto14IdProg
  | .root b => if b then qto14SyntaxReverse qto14RootProg else qto14RootProg
  | .branch as bs => qto14TriProg qto14IdProg (qtc15WordSource bs) (qtc15WordSource as)
  | .seq p q => qto14SeqProg (qtc15TreeSource p) (qtc15TreeSource q)

theorem qtc15SignSource_basis (b : Bool) (x : Tree) :
    qto14Action (qto14Denote (qtc15SignSource b)) (Finsupp.single x 1) =
      qtc15Sign b • Finsupp.single x 1 := by
  cases b
  · simp [qtc15SignSource, qtc15Sign, qto14IdProg_denote, qto14Identity_action]
  · simpa [qtc15SignSource, qtc15Sign, qtc15Omega_four] using
      qto14Source_phase_power 4 x

theorem qtc15WordSource_basis (bs : List Bool) (x : Tree) :
    qto14Action (qto14Denote (qtc15WordSource bs)) (Finsupp.single x 1) =
      qtc15Word bs • Finsupp.single x 1 := by
  induction bs with
  | nil => simp [qtc15WordSource, qtc15Word, qto14IdProg_denote, qto14Identity_action]
  | cons b bs ih =>
    simp only [qtc15WordSource, qto14Denote_seq, qto14Action_comp, LinearMap.comp_apply,
      qtc15SignSource_basis, map_smul, ih, qtc15Word, smul_smul]
    rw [mul_comm]

theorem qtc15WordSource_column (bs : List Bool) (x : Tree) :
    (qto14Denote (qtc15WordSource bs)).column x =
      qtc15Word bs • Finsupp.single x 1 := by
  simpa only [qto14Action_single, one_smul] using qtc15WordSource_basis bs x

theorem qtc15BranchSource_basis (as bs : List Bool) (i : Bool) (r : Tree) :
    qto14Action (qto14Denote (qtc15TreeSource (.branch as bs)))
        (Finsupp.single (qto14Port i r) 1) =
      (if i then qtc15Word bs else qtc15Word as) • Finsupp.single (qto14Port i r) 1 := by
  change qto14Action (qto14Tri (qto14Denote qto14IdProg)
    (qto14Denote (qtc15WordSource bs)) (qto14Denote (qtc15WordSource as))) _ = _
  cases i <;>
    simp [qto14Tri, qto14Guard, qto14ShapeProjection, qto14Action_add,
      qto14Action_comp, LinearMap.comp_apply, qto14IdProg_denote,
      qto14Identity_action, qtc15WordSource_column, qto14Shape, qto14Port, qto14Bit]

theorem qtc15TreeSource_basis (p : qtc15Source) (i : Bool) (r : Tree) :
    qto14Action (qto14Denote (qtc15TreeSource p)) (Finsupp.single (qto14Port i r) 1) =
      (qtc15Denote p) false i • Finsupp.single (qto14Port false r) 1 +
      (qtc15Denote p) true i • Finsupp.single (qto14Port true r) 1 := by
  induction p generalizing i with
  | skip =>
    cases i <;> simp [qtc15TreeSource, qtc15Denote, qto14IdProg_denote,
      qto14Identity_action, Matrix.one_apply]
  | root b =>
    cases b
    · exact qto14Gate_basis qto14V i r
    · simpa only [qtc15TreeSource, ite_true, qtc15Denote, qto14Denote_reverse,
        qto14Denote_root, qto14Root, qto14Gate_dagger] using
        qto14Gate_basis qto14V.conjTranspose i r
  | branch as bs =>
    rw [qtc15BranchSource_basis]
    cases i <;> simp [qtc15Denote, qtc15BranchMatrix, Matrix.diagonal]
  | seq p q ihp ihq =>
    simp only [qtc15TreeSource, qto14Denote_seq, qto14Action_comp, LinearMap.comp_apply,
      ihp, map_add, map_smul, ihq, qtc15Denote, Matrix.mul_apply, Fintype.sum_bool]
    module

def qtc15PortVector (r : Tree) (v : Bool → ℂ) : qto14Vec Tree :=
  v false • Finsupp.single (qto14Port false r) 1 +
    v true • Finsupp.single (qto14Port true r) 1

theorem qtc15TreeSource_vector (p : qtc15Source) (r : Tree) (v : Bool → ℂ) :
    qto14Action (qto14Denote (qtc15TreeSource p)) (qtc15PortVector r v) =
      qtc15PortVector r ((qtc15Denote p).mulVec v) := by
  simp only [qtc15PortVector, map_add, map_smul, qtc15TreeSource_basis,
    Matrix.mulVec, dotProduct, Fintype.sum_bool]
  module

def qtc15ReadPortAt (p : qtc15Source) (r : Tree) (j : Fin (qtc15Time p + 1))
    (v : qtc15Register p → ℂ) : qto14Vec Tree :=
  qtc15PortVector r (fun b => v (j, b))

def qtc15ReadPort (p : qtc15Source) (r : Tree) (v : qtc15Register p → ℂ) : qto14Vec Tree :=
  qtc15ReadPortAt p r ⟨0, by omega⟩ v

theorem qtc15ReadPortAt_embed (p : qtc15Source) (r : Tree)
    (j : Fin (qtc15Time p + 1)) (v : Bool → ℂ) :
    qtc15ReadPortAt p r j (qtc15Embed (qtc15Time p) j v) = qtc15PortVector r v := by
  unfold qtc15ReadPortAt
  apply congrArg (qtc15PortVector r)
  funext b
  simp [qtc15Embed]

/-- The actual matrix power realizes the imported source on the terminal common slice. -/
theorem qtc15Compiled_tree_power (p : qtc15Source) (r : Tree) (v : Bool → ℂ) :
    qtc15ReadPortAt p r ⟨qtc15Time p, by omega⟩
        (((qtc15Step (qtc15Compile p) (qtc15Time p)) ^ qtc15Time p).mulVec
          (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ v)) =
      qto14Action (qto14Denote (qtc15TreeSource p)) (qtc15PortVector r v) := by
  rw [qtc15Source_power, qtc15ReadPortAt_embed, qtc15TreeSource_vector]

/-- Source-denotation agreement after a FULL-state clean execution theorem. -/
theorem qtc15Compiled_tree_denotation (p : qtc15Source) (r : Tree) (v : Bool → ℂ) :
    qtc15ReadPort p r ((qtc15CleanMatrix p).mulVec
        (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ v)) =
      qto14Action (qto14Denote (qtc15TreeSource p)) (qtc15PortVector r v) := by
  rw [qtc15Clean_power, qtc15ReadPort, qtc15ReadPortAt_embed, qtc15TreeSource_vector]

end
end Gat
end TreeCalculus
