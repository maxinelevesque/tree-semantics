/-
# Denotation and correctness of the constructive finite compiler

Source conditionals denote the independent products of their two sign-phase
words. The compiled list instead interleaves these words, padding only with
identities. Its denotation is proved equal to the source denotation, without
assuming equal arm lengths. Every emitted instruction and source is unitary.
The root is exactly the existing CHKS matrix qto14V.

Not proved here. The sign primitive is specified as either +1 or -1 on the chosen
qubit, and this module does not assert a round-14 tree-interpreter cost for
it. The actual finite clocked matrix power is in QTreeSync15Power.
-/
import TreeCalculus.QTreeSync15Clock
import TreeCalculusMathlib.QTreeOperatorsGates
import TreeCalculusMathlib.QTreeMachineMatrix

namespace TreeCalculus
namespace Gat

noncomputable section

def qtc15Sign (b : Bool) : ℂ := if b then -1 else 1

def qtc15SignMatrix (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun i => if i then qtc15Sign b else qtc15Sign a)

def qtc15GateMatrix : qtc15Gate → Matrix Bool Bool ℂ
  | .root b => if b then qto14V.conjTranspose else qto14V
  | .sign a b => qtc15SignMatrix a b

def qtc15Word : List Bool → ℂ
  | [] => 1
  | b :: bs => qtc15Word bs * qtc15Sign b

def qtc15BranchMatrix (as bs : List Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun i => if i then qtc15Word bs else qtc15Word as)

/-- This definition traverses source syntax, independently of compilation. -/
def qtc15Denote : qtc15Source → Matrix Bool Bool ℂ
  | .skip => 1
  | .root b => if b then qto14V.conjTranspose else qto14V
  | .branch as bs => qtc15BranchMatrix as bs
  | .seq p q => qtc15Denote q * qtc15Denote p

def qtc15ListMatrix : List qtc15Gate → Matrix Bool Bool ℂ
  | [] => 1
  | g :: gs => qtc15ListMatrix gs * qtc15GateMatrix g

theorem qtc15IdentityGate : qtc15GateMatrix (.sign false false) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [qtc15GateMatrix, qtc15SignMatrix, qtc15Sign,
    Matrix.diagonal, Matrix.one_apply]

theorem qtc15Gate_unitary (g : qtc15Gate) :
    (qtc15GateMatrix g).conjTranspose * qtc15GateMatrix g = 1 ∧
      qtc15GateMatrix g * (qtc15GateMatrix g).conjTranspose = 1 := by
  cases g with
  | root b =>
    cases b
    · exact ⟨qto14V_unitary_left, qto14V_unitary_right⟩
    · constructor
      · simpa [qtc15GateMatrix] using qto14V_unitary_right
      · simpa [qtc15GateMatrix] using qto14V_unitary_left
  | sign a b =>
    have hn : ∀ i : Bool,
        star (if i then qtc15Sign b else qtc15Sign a) *
          (if i then qtc15Sign b else qtc15Sign a) = 1 := by
      intro i
      cases i <;> cases a <;> cases b <;> simp [qtc15Sign]
    exact ⟨qtm14Diagonal_left _ hn, qtm14Diagonal_right _ hn⟩

theorem qtc15List_unitary (gs : List qtc15Gate) :
    (qtc15ListMatrix gs).conjTranspose * qtc15ListMatrix gs = 1 ∧
      qtc15ListMatrix gs * (qtc15ListMatrix gs).conjTranspose = 1 := by
  induction gs with
  | nil => simp [qtc15ListMatrix]
  | cons g gs ih =>
    exact qtm14Unitary_product _ _ ih.1 ih.2 (qtc15Gate_unitary g).1 (qtc15Gate_unitary g).2

theorem qtc15List_append (as bs : List qtc15Gate) :
    qtc15ListMatrix (as ++ bs) = qtc15ListMatrix bs * qtc15ListMatrix as := by
  induction as with
  | nil => simp [qtc15ListMatrix]
  | cons a as ih => simp [qtc15ListMatrix, ih, Matrix.mul_assoc]

theorem qtc15Pad_denote (as bs : List Bool) :
    qtc15ListMatrix (qtc15Pad as bs) = qtc15BranchMatrix as bs := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil =>
      ext i j
      cases i <;> cases j <;> simp [qtc15Pad, qtc15ListMatrix,
        qtc15BranchMatrix, qtc15Word, Matrix.diagonal, Matrix.one_apply]
    | cons b bs ih =>
      simp only [qtc15Pad, qtc15ListMatrix]
      rw [ih]
      ext i j
      cases i <;> cases j <;> simp [qtc15BranchMatrix, qtc15GateMatrix,
        qtc15SignMatrix, qtc15Word, qtc15Sign, Matrix.mul_apply,
        Fintype.sum_bool, Matrix.diagonal]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [qtc15Pad, qtc15ListMatrix]
      rw [ih]
      ext i j
      cases i <;> cases j <;> simp [qtc15BranchMatrix, qtc15GateMatrix,
        qtc15SignMatrix, qtc15Word, qtc15Sign, Matrix.mul_apply,
        Fintype.sum_bool, Matrix.diagonal]
    | cons b bs =>
      simp only [qtc15Pad, qtc15ListMatrix]
      rw [ih]
      ext i j
      cases i <;> cases j <;> simp [qtc15BranchMatrix, qtc15GateMatrix,
        qtc15SignMatrix, qtc15Word, Matrix.mul_apply,
        Fintype.sum_bool, Matrix.diagonal]

theorem qtc15Compile_denote (p : qtc15Source) :
    qtc15ListMatrix (qtc15Compile p) = qtc15Denote p := by
  induction p with
  | skip => rfl
  | root b => simp [qtc15Compile, qtc15ListMatrix, qtc15GateMatrix, qtc15Denote]
  | branch as bs => exact qtc15Pad_denote as bs
  | seq p q ihp ihq => simp [qtc15Compile, qtc15Denote, qtc15List_append, ihp, ihq]

theorem qtc15Source_unitary (p : qtc15Source) :
    (qtc15Denote p).conjTranspose * qtc15Denote p = 1 ∧
      qtc15Denote p * (qtc15Denote p).conjTranspose = 1 := by
  rw [← qtc15Compile_denote p]
  exact qtc15List_unitary _

def qtc15At (gs : List qtc15Gate) (t : Nat) : qtc15Gate :=
  gs[t]?.getD (.sign false false)

def qtc15Prefix (gs : List qtc15Gate) : Nat → Matrix Bool Bool ℂ
  | 0 => 1
  | t + 1 => qtc15GateMatrix (qtc15At gs t) * qtc15Prefix gs t

theorem qtc15Prefix_cons (g : qtc15Gate) (gs : List qtc15Gate) (t : Nat) :
    qtc15Prefix (g :: gs) (t + 1) = qtc15Prefix gs t * qtc15GateMatrix g := by
  induction t with
  | zero => simp [qtc15Prefix, qtc15At]
  | succ t ih =>
    change qtc15GateMatrix (qtc15At (g :: gs) (t + 1)) * qtc15Prefix (g :: gs) (t + 1) =
      (qtc15GateMatrix (qtc15At gs t) * qtc15Prefix gs t) * qtc15GateMatrix g
    rw [ih]
    simp [qtc15At, Matrix.mul_assoc]

theorem qtc15Prefix_full (gs : List qtc15Gate) :
    qtc15Prefix gs gs.length = qtc15ListMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.length_cons, qtc15Prefix_cons, ih] <;> rfl

end
end Gat
end TreeCalculus
