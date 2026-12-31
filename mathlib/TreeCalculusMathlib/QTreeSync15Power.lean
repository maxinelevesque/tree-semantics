/-
# Actual matrix powers of the compiled reversible common-clock machine

The one-step matrix is clock permutation times a block-diagonal instruction.
Its two unitary identities are proved from the emitted gates. At the exact
source-derived time its FULL vector is a single common clock slice carrying
the independent source denotation. A reversible clock permutation resets
that slice to zero. No terminal projection, trace over histories, assumed
delay implementation, assumed cleanup law or assumed power law is used.

Not proved here. This is the finite compiled machine for qtc15Source, not
qtm14QuantumStep or a compiler for arbitrary qto14Prog. Clock/register sizes
are computable, but no hardware gate-synthesis cost or unbounded halting
theorem is claimed. The observation horizon remains T < T+1.
-/
import TreeCalculusMathlib.QTreeSync15Denote
import Mathlib.Data.Fintype.Prod

namespace TreeCalculus
namespace Gat

noncomputable section

abbrev qtc15Space (T : Nat) := Fin (T + 1) × Bool

def qtc15ClockEquiv (T : Nat) : Fin (T + 1) ≃ Fin (T + 1) where
  toFun := qtc15Next T
  invFun := qtc15Prev T
  left_inv := qtc15Prev_next T
  right_inv := qtc15Next_prev T

def qtc15LiftClock (T : Nat) (e : Fin (T + 1) ≃ Fin (T + 1)) :
    qtc15Space T ≃ qtc15Space T := Equiv.prodCongr e (Equiv.refl Bool)

def qtc15Embed (T : Nat) (j : Fin (T + 1)) (v : Bool → ℂ) : qtc15Space T → ℂ :=
  fun x => if x.1 = j then v x.2 else 0

def qtc15Block (T : Nat) (A : Fin (T + 1) → Matrix Bool Bool ℂ) :
    Matrix (qtc15Space T) (qtc15Space T) ℂ :=
  fun x y => if x.1 = y.1 then A y.1 x.2 y.2 else 0

theorem qtc15Block_one (T : Nat) :
    qtc15Block T (fun _ => 1) = 1 := by
  ext ⟨j, b⟩ ⟨k, c⟩
  by_cases h : j = k
  · subst k
    simp [qtc15Block, Matrix.one_apply]
  · simp [qtc15Block, Matrix.one_apply, h]

theorem qtc15Block_mul (T : Nat) (A B : Fin (T + 1) → Matrix Bool Bool ℂ) :
    qtc15Block T A * qtc15Block T B = qtc15Block T (fun j => A j * B j) := by
  ext ⟨j, b⟩ ⟨k, c⟩
  simp [qtc15Block, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    Finset.sum_ite_irrel, eq_comm]

theorem qtc15Block_dagger (T : Nat) (A : Fin (T + 1) → Matrix Bool Bool ℂ) :
    (qtc15Block T A).conjTranspose = qtc15Block T (fun j => (A j).conjTranspose) := by
  ext ⟨j, b⟩ ⟨k, c⟩
  by_cases h : j = k
  · subst k
    simp [qtc15Block, Matrix.conjTranspose_apply]
  · simp [qtc15Block, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem qtc15Block_unitary (T : Nat) (A : Fin (T + 1) → Matrix Bool Bool ℂ)
    (hA : ∀ j, (A j).conjTranspose * A j = 1 ∧ A j * (A j).conjTranspose = 1) :
    (qtc15Block T A).conjTranspose * qtc15Block T A = 1 ∧
      qtc15Block T A * (qtc15Block T A).conjTranspose = 1 := by
  constructor
  · rw [qtc15Block_dagger, qtc15Block_mul]
    have h : (fun j => (A j).conjTranspose * A j) = fun _ => 1 :=
      funext (fun j => (hA j).1)
    rw [h, qtc15Block_one]
  · rw [qtc15Block_dagger, qtc15Block_mul]
    have h : (fun j => A j * (A j).conjTranspose) = fun _ => 1 :=
      funext (fun j => (hA j).2)
    rw [h, qtc15Block_one]

theorem qtc15Block_embed (T : Nat) (A : Fin (T + 1) → Matrix Bool Bool ℂ)
    (j : Fin (T + 1)) (v : Bool → ℂ) :
    (qtc15Block T A).mulVec (qtc15Embed T j v) =
      qtc15Embed T j ((A j).mulVec v) := by
  funext ⟨k, c⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, qtc15Block, qtc15Embed,
    mul_ite, ite_mul, Finset.sum_ite_irrel, eq_comm]

theorem qtc15Lift_embed (T : Nat) (e : Fin (T + 1) ≃ Fin (T + 1))
    (j : Fin (T + 1)) (v : Bool → ℂ) :
    (qtm14PermMatrix (qtc15LiftClock T e)).mulVec (qtc15Embed T j v) =
      qtc15Embed T (e j) v := by
  funext ⟨k, c⟩
  cases c <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      qtm14PermMatrix, qtc15LiftClock, qtc15Embed, mul_ite, ite_mul,
      Finset.sum_ite_irrel, eq_comm]

def qtc15Step (gs : List qtc15Gate) (T : Nat) :
    Matrix (qtc15Space T) (qtc15Space T) ℂ :=
  qtm14PermMatrix (qtc15LiftClock T (qtc15ClockEquiv T)) *
    qtc15Block T (fun j => qtc15GateMatrix (qtc15At gs j.val))

theorem qtc15Step_unitary (gs : List qtc15Gate) (T : Nat) :
    (qtc15Step gs T).conjTranspose * qtc15Step gs T = 1 ∧
      qtc15Step gs T * (qtc15Step gs T).conjTranspose = 1 := by
  have hb := qtc15Block_unitary T (fun j => qtc15GateMatrix (qtc15At gs j.val))
    (fun j => qtc15Gate_unitary (qtc15At gs j.val))
  exact qtm14Unitary_product _ _ (qtm14PermMatrix_left _)
    (qtm14PermMatrix_right _) hb.1 hb.2

theorem qtc15Step_embed (gs : List qtc15Gate) (T : Nat)
    (j : Fin (T + 1)) (v : Bool → ℂ) :
    (qtc15Step gs T).mulVec (qtc15Embed T j v) =
      qtc15Embed T (qtc15Next T j) ((qtc15GateMatrix (qtc15At gs j.val)).mulVec v) := by
  rw [qtc15Step, ← Matrix.mulVec_mulVec, qtc15Block_embed, qtc15Lift_embed] <;> rfl

/-- An executable reverse step decrements the clock and applies that gate's dagger. -/
theorem qtc15Step_reverse (gs : List qtc15Gate) (T : Nat)
    (j : Fin (T + 1)) (v : Bool → ℂ) :
    (qtc15Step gs T).conjTranspose.mulVec (qtc15Embed T j v) =
      qtc15Embed T (qtc15Prev T j)
        ((qtc15GateMatrix (qtc15At gs (qtc15Prev T j).val)).conjTranspose.mulVec v) := by
  let G := qtc15GateMatrix (qtc15At gs (qtc15Prev T j).val)
  have hf : (qtc15Step gs T).mulVec
      (qtc15Embed T (qtc15Prev T j) (G.conjTranspose.mulVec v)) = qtc15Embed T j v := by
    rw [qtc15Step_embed, qtc15Next_prev, Matrix.mulVec_mulVec,
      (qtc15Gate_unitary (qtc15At gs (qtc15Prev T j).val)).2, Matrix.one_mulVec]
  rw [← hf, Matrix.mulVec_mulVec, (qtc15Step_unitary gs T).1, Matrix.one_mulVec]

theorem qtc15Delay_step (gs : List qtc15Gate) (T : Nat) (j : Fin (T + 1))
    (h : qtc15At gs j.val = .sign false false) (v : Bool → ℂ) :
    (qtc15Step gs T).mulVec (qtc15Embed T j v) = qtc15Embed T (qtc15Next T j) v := by
  rw [qtc15Step_embed, h, qtc15IdentityGate, Matrix.one_mulVec]

theorem qtc15Power_prefix (gs : List qtc15Gate) (T t : Nat) (ht : t ≤ T) (v : Bool → ℂ) :
    ((qtc15Step gs T) ^ t).mulVec (qtc15Embed T ⟨0, by omega⟩ v) =
      qtc15Embed T ⟨t, by omega⟩ ((qtc15Prefix gs t).mulVec v) := by
  revert ht
  induction t with
  | zero => intro ht; simp [qtc15Prefix]
  | succ t ih =>
    intro ht
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), qtc15Step_embed,
      qtc15Next_before T t (by omega), qtc15Prefix, ← Matrix.mulVec_mulVec]

/-- Full-state equation: all amplitudes outside the common clock are zero. -/
theorem qtc15Source_power (p : qtc15Source) (v : Bool → ℂ) :
    ((qtc15Step (qtc15Compile p) (qtc15Time p)) ^ qtc15Time p).mulVec
        (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ v) =
      qtc15Embed (qtc15Time p) ⟨qtc15Time p, by omega⟩ ((qtc15Denote p).mulVec v) := by
  have h : qtc15Prefix (qtc15Compile p) (qtc15Time p) = qtc15Denote p := by
    rw [← qtc15Compile_length p, qtc15Prefix_full, qtc15Compile_denote]
  simpa only [h] using qtc15Power_prefix (qtc15Compile p) (qtc15Time p)
    (qtc15Time p) (Nat.le_refl _) v

def qtc15Reset (T : Nat) : Fin (T + 1) ≃ Fin (T + 1) :=
  Equiv.swap ⟨0, by omega⟩ ⟨T, by omega⟩

def qtc15CleanMatrix (p : qtc15Source) :
    Matrix (qtc15Register p) (qtc15Register p) ℂ :=
  qtm14PermMatrix (qtc15LiftClock (qtc15Time p) (qtc15Reset (qtc15Time p))) *
    (qtc15Step (qtc15Compile p) (qtc15Time p)) ^ qtc15Time p

theorem qtc15Clean_power (p : qtc15Source) (v : Bool → ℂ) :
    (qtc15CleanMatrix p).mulVec (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ v) =
      qtc15Embed (qtc15Time p) ⟨0, by omega⟩ ((qtc15Denote p).mulVec v) := by
  rw [qtc15CleanMatrix, ← Matrix.mulVec_mulVec, qtc15Source_power, qtc15Lift_embed]
  simp [qtc15Reset]

theorem qtc15Unitary_pow {X : Type} [Fintype X] [DecidableEq X]
    (U : Matrix X X ℂ) (hU : U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1)
    (t : Nat) : (U ^ t).conjTranspose * U ^ t = 1 ∧ U ^ t * (U ^ t).conjTranspose = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simpa only [pow_succ'] using qtm14Unitary_product U (U ^ t) hU.1 hU.2 ih.1 ih.2

theorem qtc15Clean_unitary (p : qtc15Source) :
    (qtc15CleanMatrix p).conjTranspose * qtc15CleanMatrix p = 1 ∧
      qtc15CleanMatrix p * (qtc15CleanMatrix p).conjTranspose = 1 := by
  have hp := qtc15Unitary_pow _ (qtc15Step_unitary (qtc15Compile p) (qtc15Time p)) (qtc15Time p)
  exact qtm14Unitary_product _ _ (qtm14PermMatrix_left _) (qtm14PermMatrix_right _) hp.1 hp.2

theorem qtc15Clean_reverse (p : qtc15Source) (v : Bool → ℂ) :
    (qtc15CleanMatrix p).conjTranspose.mulVec
        (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ ((qtc15Denote p).mulVec v)) =
      qtc15Embed (qtc15Time p) ⟨0, by omega⟩ v := by
  rw [← qtc15Clean_power p v, Matrix.mulVec_mulVec, (qtc15Clean_unitary p).1,
    Matrix.one_mulVec]

theorem qtc15Finite_superposition {ι : Type} (p : qtc15Source) (S : Finset ι)
    (a : ι → ℂ) (v : ι → Bool → ℂ) :
    (qtc15CleanMatrix p).mulVec
        (qtc15Embed (qtc15Time p) ⟨0, by omega⟩ (∑ i ∈ S, a i • v i)) =
      qtc15Embed (qtc15Time p) ⟨0, by omega⟩
        (∑ i ∈ S, a i • (qtc15Denote p).mulVec (v i)) := by
  rw [qtc15Clean_power]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem qtc15Dimension_exact (p : qtc15Source) :
    Fintype.card (qtc15Register p) = qtc15Dimension p := by
  simp [qtc15Register, qtc15Dimension, Nat.mul_comm]

end
end Gat
end TreeCalculus
