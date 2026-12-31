/-
# Actual tree denotation with coherently varying data registers

Each finite register is encoded as right-nested original FLL/SSL ports.
Conditional arms are actual existing On/Rot/Push sources acting on the
remaining register. The theorem covers arbitrary amplitudes of every bit,
not a spectator tensor or a fixed data-bit remainder.

Not proved here. The final tail tree r remains external and unchanged.
This is a port-subspace theorem, not global tree unitarity. Source expansion
and schedule ticks have not been identified with qtm14 interpreter ticks.
-/
import TreeCalculus.QTreeSyncPushResources
import TreeCalculusMathlib.QTreeSyncPushPower
import TreeCalculusMathlib.QTreeSync15Tree
import TreeCalculusMathlib.QTreeOperatorsSourceFlip
import TreeCalculusMathlib.QTreeOperatorsDilationTri

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

theorem qspEncode_port (n : Nat) (b : Bool) (x : qspBits n) (r : Tree) :
    qspEncode (n + 1) (b, x) r = qto14Port b (qspEncode n x r) := rfl

def qspSecondSource (p : qto14Prog) : qto14Prog := qto14OnProg qto14IdProg p

/-- This routing lemma uses actual source denotation, with arbitrary quantum p. -/
theorem qspFlipOn_basis (p : qto14Prog) (u v : Tree) :
    qto14Action (qto14Denote (qto14FlipOnProg p)) (Finsupp.single (.fork u v) 1) =
      ((qto14Denote p).column u).mapDomain (Tree.fork v) := by
  rw [qto14Action_single, one_smul]
  change qto14Action
    (qto14Rot (qto14Comp (qto14Denote p)
      (qto14Dagger (qto14PartialKernel (qto14PushPartial .leaf)))))
    (Finsupp.single (.fork .leaf (.fork u v)) 1) = _
  rw [qto14Action_single, one_smul]
  change qto14Action
    (qto14Second (qto14Comp (qto14Denote p)
      (qto14Dagger (qto14PartialKernel (qto14PushPartial .leaf)))))
    (Finsupp.single (.fork v (.fork .leaf u)) 1) = _
  rw [qto14Second_basis]
  change (qto14Action (qto14Denote p)
    (Finsupp.single u 1)).mapDomain (Tree.fork v) = _
  simp

theorem qspSecond_basis (p : qto14Prog) (u x : Tree) :
    qto14Action (qto14Denote (qspSecondSource p)) (Finsupp.single (.fork u x) 1) =
      ((qto14Denote p).column x).mapDomain (Tree.fork u) := by
  have hi : (qto14Denote qto14IdProg).column u = Finsupp.single u 1 := by
    simpa only [qto14Action_single, one_smul] using
      show qto14Action (qto14Denote qto14IdProg) (Finsupp.single u 1) =
        Finsupp.single u 1 by rw [qto14IdProg_denote]; simp
  rw [qspSecondSource, qto14OnProg, qto14Denote_seq, qto14Action_comp,
    LinearMap.comp_apply, qspFlipOn_basis, hi, Finsupp.mapDomain_single]
  exact qspFlipOn_basis p x u

theorem qspSecond_column (p : qto14Prog) (u x : Tree) :
    (qto14Denote (qspSecondSource p)).column (.fork u x) =
      ((qto14Denote p).column x).mapDomain (Tree.fork u) := by
  simpa only [qto14Action_single, one_smul] using qspSecond_basis p u x

def qspTreeSource {n : Nat} : qspSource n → qto14Prog
  | .skip => qto14IdProg
  | .sign b => qtc15SignSource b
  | .root b => if b then qto14SyntaxReverse qto14RootProg else qto14RootProg
  | .seq p q => qto14SeqProg (qspTreeSource p) (qspTreeSource q)
  | .branch p q => qto14TriProg qto14IdProg
      (qspSecondSource (qspTreeSource q)) (qspSecondSource (qspTreeSource p))

def qspTreeVector (n : Nat) (r : Tree) (v : qspBits n → ℂ) : qto14Vec Tree :=
  ∑ x, v x • Finsupp.single (qspEncode n x r) 1

theorem qspMap_sum {ι : Type} (S : Finset ι) (f : Tree → Tree) (v : ι → qto14Vec Tree) :
    (∑ i ∈ S, v i).mapDomain f = ∑ i ∈ S, (v i).mapDomain f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, Finsupp.mapDomain_add, ih]

theorem qspTreeVector_one (n : Nat) (r : Tree) (x : qspBits n) :
    qspTreeVector n r (fun y => (1 : qspMat n) y x) =
      Finsupp.single (qspEncode n x r) 1 := by
  simp [qspTreeVector, Matrix.one_apply]

theorem qspTreeVector_head (n : Nat) (r : Tree) (M : Matrix Bool Bool ℂ)
    (a : Bool) (x : qspBits n) :
    qspTreeVector (n + 1) r (fun y => qspHead M y (a, x)) =
      M false a • Finsupp.single (qto14Port false (qspEncode n x r)) 1 +
        M true a • Finsupp.single (qto14Port true (qspEncode n x r)) 1 := by
  simp [qspTreeVector, qspHead, Fintype.sum_prod_type,
    ite_smul, qspEncode_port, eq_comm]
  exact add_comm _ _

theorem qspTreeVector_mux (n : Nat) (r : Tree) (A B : qspMat n)
    (a : Bool) (x : qspBits n) :
    qspTreeVector (n + 1) r (fun y => qspMux A B y (a, x)) =
      (qspTreeVector n r (fun y => (if a then B else A) y x)).mapDomain
        (Tree.fork (qto14Bit a)) := by
  cases a <;>
    simp [qspTreeVector, qspMux, Fintype.sum_prod_type,
      qspMap_sum, qspEncode_port, qto14Port]

theorem qspProjection_port (a : Bool) (v : qto14Vec Tree) :
    qto14Action (qto14ShapeProjection (if a then 1 else 2))
        (v.mapDomain (Tree.fork (qto14Bit a))) =
      v.mapDomain (Tree.fork (qto14Bit a)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [Finsupp.mapDomain_add, map_add, hv, hw]
  | single x z =>
    cases a <;> simp [qto14ShapeProjection,
      qto14Shape, qto14Bit]

/-- Every source constructor agrees with actual imported qto14Denote. -/
theorem qspTreeSource_basis {n : Nat} (p : qspSource n) :
    ∀ (x : qspBits n) (r : Tree),
    qto14Action (qto14Denote (qspTreeSource p)) (Finsupp.single (qspEncode n x r) 1) =
      qspTreeVector n r (fun y => qspDenote p y x) := by
  induction p with
  | @skip n =>
    intro x r
    rw [qspTreeSource, qto14IdProg_denote, qto14Identity_action]
    simpa [qspDenote] using (qspTreeVector_one n r x).symm
  | @sign n b =>
    intro x r
    rw [qspTreeSource, qtc15SignSource_basis]
    simp [qspTreeVector, qspDenote, Matrix.one_apply, ite_smul]
  | @root n b =>
    intro ⟨a, x⟩ r
    rw [qspDenote, qspTreeVector_head]
    exact qtc15TreeSource_basis (.root b) a (qspEncode n x r)
  | @seq n p q ihp ihq =>
    intro x r
    simp only [qspTreeSource, qto14Denote_seq, qto14Action_comp, LinearMap.comp_apply,
      ihp, qspTreeVector, map_sum, map_smul, ihq, qspDenote, Matrix.mul_apply,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_comm]
  | @branch n p q ihp ihq =>
    intro ⟨a, x⟩ r
    rw [qto14Action_single, one_smul]
    change (qto14Tri (qto14Denote qto14IdProg)
      (qto14Denote (qspSecondSource (qspTreeSource q)))
      (qto14Denote (qspSecondSource (qspTreeSource p)))).column
        (qto14Port a (qspEncode n x r)) = _
    rw [qto14Tri_column]
    change _ = qspTreeVector (n + 1) r (fun y => qspMux (qspDenote p) (qspDenote q) y (a, x))
    rw [qspTreeVector_mux]
    have hp : (qto14Denote (qspTreeSource p)).column (qspEncode n x r) =
        qspTreeVector n r (fun y => qspDenote p y x) := by simpa using ihp x r
    have hq : (qto14Denote (qspTreeSource q)).column (qspEncode n x r) =
        qspTreeVector n r (fun y => qspDenote q y x) := by simpa using ihq x r
    cases a
    · change qto14Action (qto14ShapeProjection 2)
        ((qto14Denote (qspSecondSource (qspTreeSource p))).column
          (.fork (qto14Bit false) (qspEncode n x r))) = _
      rw [qspSecond_column, hp]
      exact qspProjection_port false _
    · change qto14Action (qto14ShapeProjection 1)
        ((qto14Denote (qspSecondSource (qspTreeSource q))).column
          (.fork (qto14Bit true) (qspEncode n x r))) = _
      rw [qspSecond_column, hq]
      exact qspProjection_port true _

theorem qspTreeSource_vector {n : Nat} (p : qspSource n) (r : Tree) (v : qspBits n → ℂ) :
    qto14Action (qto14Denote (qspTreeSource p)) (qspTreeVector n r v) =
      qspTreeVector n r ((qspDenote p).mulVec v) := by
  simp only [qspTreeVector, map_sum, map_smul, qspTreeSource_basis,
    Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm]

/-- Actual source semantics follows a previously established FULL register equality. -/
theorem qspCompiled_tree {n : Nat} (p : qspSource n) (T : Nat) (hT : qspTime p ≤ T)
    (r : Tree) (v : qspBits n → ℂ) :
    qspTreeVector n r (fun x => ((qspClean p T).mulVec
      (qspEmbed n T ⟨0, by omega⟩ v)) (⟨0, by omega⟩, x)) =
      qto14Action (qto14Denote (qspTreeSource p)) (qspTreeVector n r v) := by
  rw [qspClean_power p T hT, qspTreeSource_vector]
  congr 1

end
end Gat
end TreeCalculus
