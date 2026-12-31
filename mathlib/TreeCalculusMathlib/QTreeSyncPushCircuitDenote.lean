/-
# Exact static circuit lowering and actual-tree commutation

The declared exact primitives are signed V on one logical bit and -1 phase,
each with an explicit finite list of positive/negative controls. The backend
has independent list semantics, eliminates mux/padding, and agrees exactly
with both the source matrix and existing signed tree denotation. Global and
relative phases are kept; equality is not modulo phase.

Not proved here. This is synthesis to controlled-root/sign primitives, not
a Clifford+T decomposition of unbounded-control gates. The five-gate two-bit
example uses V, controlled V, controlled V-dagger and controlled-controlled
global minus (CZ). No physical qubit decode/reset/routing cost is inferred.
-/
import TreeCalculus.QTreeSyncPushCircuit
import TreeCalculusMathlib.QTreeSyncPushExample

namespace TreeCalculus
namespace Gat

noncomputable section

def qspAtomMatrix {n : Nat} : qspAtom n → qspMat n
  | .sign => -(1 : qspMat _)
  | .root b => qspHead (if b then qto14V.conjTranspose else qto14V)
  | .ctrl b a => if b then qspMux 1 (qspAtomMatrix a) else qspMux (qspAtomMatrix a) 1

def qspCircuitMatrix {n : Nat} : List (qspAtom n) → qspMat n
  | [] => 1
  | a :: as => qspCircuitMatrix as * qspAtomMatrix a

theorem qspCircuitMatrix_append {n : Nat} (as bs : List (qspAtom n)) :
    qspCircuitMatrix (as ++ bs) = qspCircuitMatrix bs * qspCircuitMatrix as := by
  induction as with
  | nil => simp [qspCircuitMatrix]
  | cons a as ih => simp [qspCircuitMatrix, ih, Matrix.mul_assoc]

theorem qspCircuitMatrix_control_false {n : Nat} (as : List (qspAtom n)) :
    qspCircuitMatrix (as.map (.ctrl false)) = qspMux (qspCircuitMatrix as) 1 := by
  induction as with
  | nil => simp [qspCircuitMatrix, qspMux_one]
  | cons a as ih => simp [qspCircuitMatrix, qspAtomMatrix, ih, qspMux_mul]

theorem qspCircuitMatrix_control_true {n : Nat} (as : List (qspAtom n)) :
    qspCircuitMatrix (as.map (.ctrl true)) = qspMux 1 (qspCircuitMatrix as) := by
  induction as with
  | nil => simp [qspCircuitMatrix, qspMux_one]
  | cons a as ih => simp [qspCircuitMatrix, qspAtomMatrix, ih, qspMux_mul]

theorem qspLower_correct {n : Nat} (g : qspGate n) :
    qspCircuitMatrix (qspLower g) = qspGateMatrix g := by
  induction g with
  | idle => rfl
  | sign b => cases b <;> simp [qspLower, qspCircuitMatrix, qspAtomMatrix, qspGateMatrix, qtc15Sign]
  | root b => simp [qspLower, qspCircuitMatrix, qspAtomMatrix, qspGateMatrix]
  | mux a b iha ihb =>
    simp [qspLower, qspCircuitMatrix_append, qspCircuitMatrix_control_false,
      qspCircuitMatrix_control_true, qspMux_mul, iha, ihb, qspGateMatrix]

theorem qspLowerList_correct {n : Nat} (gs : List (qspGate n)) :
    qspCircuitMatrix (gs.flatMap qspLower) = qspListMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [List.flatMap_cons, qspCircuitMatrix_append, qspLower_correct, ih, qspListMatrix]

theorem qspCircuit_correct {n : Nat} (p : qspSource n) :
    qspCircuitMatrix (qspCircuit p) = qspDenote p := by
  rw [qspCircuit, qspLowerList_correct, qspCompile_denote]

theorem qspCircuit_unitary {n : Nat} (p : qspSource n) :
    (qspCircuitMatrix (qspCircuit p)).conjTranspose * qspCircuitMatrix (qspCircuit p) = 1 ∧
      qspCircuitMatrix (qspCircuit p) * (qspCircuitMatrix (qspCircuit p)).conjTranspose = 1 := by
  rw [qspCircuit_correct]
  exact qspSource_unitary p

def qspAtomSource {n : Nat} : qspAtom n → qspSource n
  | .sign => .sign true
  | .root b => .root b
  | .ctrl b a => if b then .branch .skip (qspAtomSource a) else .branch (qspAtomSource a) .skip

def qspCircuitSource {n : Nat} : List (qspAtom n) → qspSource n
  | [] => .skip
  | a :: as => .seq (qspAtomSource a) (qspCircuitSource as)

theorem qspAtomSource_denote {n : Nat} (a : qspAtom n) :
    qspDenote (qspAtomSource a) = qspAtomMatrix a := by
  induction a with
  | sign => simp [qspAtomSource, qspDenote, qspAtomMatrix, qtc15Sign]
  | root b => rfl
  | ctrl b a ih => cases b <;> simp [qspAtomSource, qspAtomMatrix, qspDenote, ih]

theorem qspCircuitSource_denote {n : Nat} (as : List (qspAtom n)) :
    qspDenote (qspCircuitSource as) = qspCircuitMatrix as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [qspCircuitSource, qspDenote, qspCircuitMatrix, qspAtomSource_denote, ih]

/-- A commuting encoding equation with the actual existing tree operators. -/
theorem qspCircuit_tree {n : Nat} (as : List (qspAtom n)) (r : Tree) (v : qspBits n → ℂ) :
    qto14Action (qto14Denote (qspTreeSource (qspCircuitSource as))) (qspTreeVector n r v) =
      qspTreeVector n r ((qspCircuitMatrix as).mulVec v) := by
  rw [qspTreeSource_vector, qspCircuitSource_denote]

theorem qspCircuit_source_tree {n : Nat} (p : qspSource n) (r : Tree) (v : qspBits n → ℂ) :
    qto14Action (qto14Denote (qspTreeSource (qspCircuitSource (qspCircuit p))))
        (qspTreeVector n r v) =
      qto14Action (qto14Denote (qspTreeSource p)) (qspTreeVector n r v) := by
  rw [qspCircuit_tree, qspCircuit_correct, qspTreeSource_vector]

theorem qspCircuit_clean_agreement {n : Nat} (p : qspSource n) (T : Nat)
    (hT : qspTime p ≤ T) (v : qspBits n → ℂ) :
    (qspClean p T).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨0, by omega⟩ ((qspCircuitMatrix (qspCircuit p)).mulVec v) := by
  rw [qspClean_power p T hT, qspCircuit_correct]

/-- The same exact interference as the six-tick synchronized architecture,
now expressed by five controlled primitives with four explicit controls. -/
theorem qspExample_circuit_interference :
    (qspCircuitMatrix (qspCircuit qspExample)).mulVec (qspFour 1 0 0 (-1)) =
      qspFour 0 (-Complex.I) (-Complex.I) 0 := by
  rw [qspCircuit_correct]
  exact qspExample_interference

theorem qspExample_determinant :
    let w := (qspDenote qspExample).mulVec (qspFour 1 0 0 0)
    w (false, false, ()) * w (true, true, ()) -
      w (false, true, ()) * w (true, false, ()) = (1 / 2 : ℂ) := by
  dsimp only
  rw [qspExample_active]
  apply Complex.ext <;>
    norm_num [qspFour, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- A precise non-spectator witness: a product basis input has a non-product
output, proved by its nonzero two-by-two amplitude determinant. -/
theorem qspExample_not_product :
    ¬ ∃ s t : Bool → ℂ, ∀ a b : Bool,
      ((qspDenote qspExample).mulVec (qspFour 1 0 0 0)) (a, b, ()) = s a * t b := by
  rintro ⟨s, t, h⟩
  have hd := qspExample_determinant
  dsimp only at hd
  rw [h false false, h true true, h false true, h true false] at hd
  have hz : s false * t false * (s true * t true) -
      s false * t true * (s true * t false) = 0 := by ring
  rw [hz] at hd
  norm_num at hd

end
end Gat
end TreeCalculus
