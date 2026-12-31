/-
# Independent register semantics and recursive unequal-arm correctness

The source denotation traverses source syntax, not the compiled schedule.
Both unitary identities follow from the actual CHKS root and scalar signs.
The compiler theorem includes recursive controlled arms of unequal lengths.

Not proved here. Logical-register matrices are not hardware circuits or
qtm14 transitions. Actual existing tree sources are related in the Tree
companion. This lane has no contractions or postselection.
-/
import TreeCalculus.QTreeSyncPushSource
import TreeCalculusMathlib.QTreeSync15Power

namespace TreeCalculus
namespace Gat

noncomputable section

/- Canonical product instances make every unfolded width use the same finite
sum and identity matrix as the corresponding head/mux lemma. -/
@[reducible] instance qspBitsFintype : (n : Nat) → Fintype (qspBits n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    letI := qspBitsFintype n
    exact inferInstanceAs (Fintype (Bool × qspBits n))

@[reducible] instance qspBitsDecidableEq : (n : Nat) → DecidableEq (qspBits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by
    letI := qspBitsDecidableEq n
    exact inferInstanceAs (DecidableEq (Bool × qspBits n))

abbrev qspMat (n : Nat) := Matrix (qspBits n) (qspBits n) ℂ

/-- A gate on the head bit, with all coherently varying tail bits retained. -/
def qspHead {X : Type} [DecidableEq X] (M : Matrix Bool Bool ℂ) :
    Matrix (Bool × X) (Bool × X) ℂ :=
  fun x y => if x.2 = y.2 then M x.1 y.1 else 0

/-- The selector is read on both sides and never changed by either arm. -/
def qspMux {X : Type} (A B : Matrix X X ℂ) : Matrix (Bool × X) (Bool × X) ℂ :=
  fun x y => if x.1 = y.1 then (if y.1 then B else A) x.2 y.2 else 0

theorem qspMux_one {X : Type} [DecidableEq X] :
    qspMux (1 : Matrix X X ℂ) 1 = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> simp [qspMux, Matrix.one_apply]

theorem qspMux_mul {X : Type} [Fintype X]
    (A B C D : Matrix X X ℂ) :
    qspMux A B * qspMux C D = qspMux (A * C) (B * D) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;>
    simp [qspMux, Matrix.mul_apply, Fintype.sum_prod_type]

theorem qspMux_dagger {X : Type} (A B : Matrix X X ℂ) :
    (qspMux A B).conjTranspose = qspMux A.conjTranspose B.conjTranspose := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> simp [qspMux, Matrix.conjTranspose_apply]

theorem qspMux_unitary {X : Type} [Fintype X] [DecidableEq X]
    (A B : Matrix X X ℂ)
    (hA : A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) :
    (qspMux A B).conjTranspose * qspMux A B = 1 ∧
      qspMux A B * (qspMux A B).conjTranspose = 1 := by
  constructor
  · rw [qspMux_dagger, qspMux_mul, hA.1, hB.1, qspMux_one]
  · rw [qspMux_dagger, qspMux_mul, hA.2, hB.2, qspMux_one]

theorem qspHead_one {X : Type} [DecidableEq X] :
    qspHead (X := X) (1 : Matrix Bool Bool ℂ) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h : x = y
  · subst y; simp [qspHead, Matrix.one_apply]
  · simp [qspHead, h]

theorem qspHead_mul {X : Type} [Fintype X] [DecidableEq X]
    (A B : Matrix Bool Bool ℂ) :
    qspHead (X := X) A * qspHead B = qspHead (A * B) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp [qspHead, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    Finset.sum_ite_irrel, eq_comm]

theorem qspHead_dagger {X : Type} [DecidableEq X] (A : Matrix Bool Bool ℂ) :
    (qspHead (X := X) A).conjTranspose = qspHead A.conjTranspose := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h : x = y
  · subst y; simp [qspHead, Matrix.conjTranspose_apply]
  · simp [qspHead, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem qspHead_unitary {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix Bool Bool ℂ)
    (hA : A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1) :
    (qspHead (X := X) A).conjTranspose * qspHead A = 1 ∧
      qspHead A * (qspHead (X := X) A).conjTranspose = 1 := by
  constructor
  · rw [qspHead_dagger, qspHead_mul, hA.1, qspHead_one]
  · rw [qspHead_dagger, qspHead_mul, hA.2, qspHead_one]

def qspGateMatrix {n : Nat} : qspGate n → qspMat n
  | .idle => 1
  | .sign b => qtc15Sign b • 1
  | .root b => qspHead (if b then qto14V.conjTranspose else qto14V)
  | .mux a b => qspMux (qspGateMatrix a) (qspGateMatrix b)

/-- Independent specification: it never calls qspCompile or qspPad. -/
def qspDenote {n : Nat} : qspSource n → qspMat n
  | .skip => 1
  | .sign b => qtc15Sign b • 1
  | .root b => qspHead (if b then qto14V.conjTranspose else qto14V)
  | .seq p q => qspDenote q * qspDenote p
  | .branch p q => qspMux (qspDenote p) (qspDenote q)

def qspListMatrix {n : Nat} : List (qspGate n) → qspMat n
  | [] => 1
  | g :: gs => qspListMatrix gs * qspGateMatrix g

theorem qspGate_unitary {n : Nat} (g : qspGate n) :
    (qspGateMatrix g).conjTranspose * qspGateMatrix g = 1 ∧
      qspGateMatrix g * (qspGateMatrix g).conjTranspose = 1 := by
  induction g with
  | idle => simp [qspGateMatrix]
  | sign b => cases b <;> simp [qspGateMatrix, qtc15Sign]
  | root b =>
    apply qspHead_unitary
    cases b
    · exact ⟨qto14V_unitary_left, qto14V_unitary_right⟩
    · simpa using And.intro qto14V_unitary_right qto14V_unitary_left
  | mux a b iha ihb => exact qspMux_unitary _ _ iha ihb

theorem qspList_unitary {n : Nat} (gs : List (qspGate n)) :
    (qspListMatrix gs).conjTranspose * qspListMatrix gs = 1 ∧
      qspListMatrix gs * (qspListMatrix gs).conjTranspose = 1 := by
  induction gs with
  | nil => simp [qspListMatrix]
  | cons g gs ih =>
    exact qtm14Unitary_product _ _ ih.1 ih.2 (qspGate_unitary g).1 (qspGate_unitary g).2

theorem qspList_append {n : Nat} (as bs : List (qspGate n)) :
    qspListMatrix (as ++ bs) = qspListMatrix bs * qspListMatrix as := by
  induction as with
  | nil => simp [qspListMatrix]
  | cons a as ih => simp [qspListMatrix, ih, Matrix.mul_assoc]

theorem qspPad_denote {n : Nat} (as bs : List (qspGate n)) :
    qspListMatrix (qspPad as bs) = qspMux (qspListMatrix as) (qspListMatrix bs) := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil =>
      simpa only [qspPad, qspListMatrix] using (qspMux_one (X := qspBits n)).symm
    | cons b bs ih =>
      simpa only [qspPad, qspListMatrix, qspGateMatrix, ih, one_mul] using
        qspMux_mul (1 : qspMat n) (qspListMatrix bs) 1 (qspGateMatrix b)
  | cons a as ih =>
    cases bs with
    | nil =>
      simpa only [qspPad, qspListMatrix, qspGateMatrix, ih, mul_one] using
        qspMux_mul (qspListMatrix as) (1 : qspMat n) (qspGateMatrix a) 1
    | cons b bs =>
      simpa only [qspPad, qspListMatrix, qspGateMatrix, ih] using
        qspMux_mul (qspListMatrix as) (qspListMatrix bs) (qspGateMatrix a) (qspGateMatrix b)

theorem qspCompile_denote {n : Nat} (p : qspSource n) :
    qspListMatrix (qspCompile p) = qspDenote p := by
  induction p with
  | skip => rfl
  | sign b => simp [qspCompile, qspListMatrix, qspGateMatrix, qspDenote]
  | @root n b =>
    simpa only [qspCompile, qspListMatrix, qspGateMatrix, qspDenote] using
      one_mul (qspHead (X := qspBits n) (if b then qto14V.conjTranspose else qto14V))
  | seq p q ihp ihq => simp [qspCompile, qspDenote, qspList_append, ihp, ihq]
  | branch p q ihp ihq =>
    simpa only [qspCompile, qspDenote, ihp, ihq] using
      qspPad_denote (qspCompile p) (qspCompile q)

theorem qspSource_unitary {n : Nat} (p : qspSource n) :
    (qspDenote p).conjTranspose * qspDenote p = 1 ∧
      qspDenote p * (qspDenote p).conjTranspose = 1 := by
  rw [← qspCompile_denote p]
  exact qspList_unitary _

theorem qspDenote_reverse {n : Nat} (p : qspSource n) :
    qspDenote (qspReverse p) = (qspDenote p).conjTranspose := by
  induction p with
  | skip => simp [qspReverse, qspDenote]
  | sign b => cases b <;> simp [qspReverse, qspDenote, qtc15Sign]
  | @root n b =>
    cases b
    · simpa only [qspReverse, qspDenote, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] using (qspHead_dagger (X := qspBits n) qto14V).symm
    · simpa [qspReverse, qspDenote] using
        (qspHead_dagger (X := qspBits n) qto14V.conjTranspose).symm
  | seq p q ihp ihq => simp [qspReverse, qspDenote, ihp, ihq, Matrix.conjTranspose_mul]
  | branch p q ihp ihq =>
    simpa only [qspReverse, qspDenote, ihp, ihq] using
      (qspMux_dagger (qspDenote p) (qspDenote q)).symm

/-- Exact no-leakage law; the selector is the original source bit, not garbage. -/
theorem qspBranch_preserves {n : Nat} (p q : qspSource n)
    (a b : Bool) (x y : qspBits n) (h : a ≠ b) :
    qspDenote (.branch p q) (a, x) (b, y) = 0 := by
  simp [qspDenote, qspMux, h]

theorem qspBits_card (n : Nat) : Fintype.card (qspBits n) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Bool × qspBits n) = 2 ^ (n + 1)
    simp [ih, pow_succ, Nat.mul_comm]

end
end Gat
end TreeCalculus
