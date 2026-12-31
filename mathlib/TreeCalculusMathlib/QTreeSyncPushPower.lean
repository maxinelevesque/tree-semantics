/-
# Full-vector execution of the recursive multi-register compiler

The common clock is paired with all n active logical bits. Both step-unitary
identities and the exact full-state power equation are derived from emitted
instructions. Reset executes one inverse clock-only step per source tick.

Not proved here. A schedule tick is not a qtm14 tick or a primitive hardware
gate. The reset is priced separately in Resources. The finite clock re-enters
after its period; no infinite termination or monotone halting claim follows.
-/
import TreeCalculusMathlib.QTreeSyncPushDenote

namespace TreeCalculus
namespace Gat

noncomputable section

abbrev qspSpace (n T : Nat) := Fin (T + 1) × qspBits n

def qspLiftClock (n T : Nat) (e : Fin (T + 1) ≃ Fin (T + 1)) :
    qspSpace n T ≃ qspSpace n T := Equiv.prodCongr e (Equiv.refl (qspBits n))

def qspEmbed (n T : Nat) (j : Fin (T + 1)) (v : qspBits n → ℂ) : qspSpace n T → ℂ :=
  fun x => if x.1 = j then v x.2 else 0

def qspBlock (n T : Nat) (A : Fin (T + 1) → qspMat n) :
    Matrix (qspSpace n T) (qspSpace n T) ℂ :=
  fun x y => if x.1 = y.1 then A y.1 x.2 y.2 else 0

theorem qspBlock_one (n T : Nat) : qspBlock n T (fun _ => 1) = 1 := by
  ext ⟨j, b⟩ ⟨k, c⟩
  by_cases h : j = k
  · subst k; simp [qspBlock, Matrix.one_apply]
  · simp [qspBlock, h]

theorem qspBlock_mul (n T : Nat) (A B : Fin (T + 1) → qspMat n) :
    qspBlock n T A * qspBlock n T B = qspBlock n T (fun j => A j * B j) := by
  ext ⟨j, b⟩ ⟨k, c⟩
  simp [qspBlock, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    Finset.sum_ite_irrel, eq_comm]

theorem qspBlock_dagger (n T : Nat) (A : Fin (T + 1) → qspMat n) :
    (qspBlock n T A).conjTranspose = qspBlock n T (fun j => (A j).conjTranspose) := by
  ext ⟨j, b⟩ ⟨k, c⟩
  by_cases h : j = k
  · subst k; simp [qspBlock, Matrix.conjTranspose_apply]
  · simp [qspBlock, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem qspBlock_unitary (n T : Nat) (A : Fin (T + 1) → qspMat n)
    (hA : ∀ j, (A j).conjTranspose * A j = 1 ∧ A j * (A j).conjTranspose = 1) :
    (qspBlock n T A).conjTranspose * qspBlock n T A = 1 ∧
      qspBlock n T A * (qspBlock n T A).conjTranspose = 1 := by
  constructor
  · rw [qspBlock_dagger, qspBlock_mul]
    have h : (fun j => (A j).conjTranspose * A j) = fun _ => 1 := funext (fun j => (hA j).1)
    rw [h, qspBlock_one]
  · rw [qspBlock_dagger, qspBlock_mul]
    have h : (fun j => A j * (A j).conjTranspose) = fun _ => 1 := funext (fun j => (hA j).2)
    rw [h, qspBlock_one]

theorem qspBlock_embed (n T : Nat) (A : Fin (T + 1) → qspMat n)
    (j : Fin (T + 1)) (v : qspBits n → ℂ) :
    (qspBlock n T A).mulVec (qspEmbed n T j v) = qspEmbed n T j ((A j).mulVec v) := by
  funext ⟨k, c⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, qspBlock, qspEmbed,
    mul_ite, ite_mul, Finset.sum_ite_irrel, eq_comm]

theorem qspLift_embed (n T : Nat) (e : Fin (T + 1) ≃ Fin (T + 1))
    (j : Fin (T + 1)) (v : qspBits n → ℂ) :
    (qtm14PermMatrix (qspLiftClock n T e)).mulVec (qspEmbed n T j v) =
      qspEmbed n T (e j) v := by
  funext ⟨k, c⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    qtm14PermMatrix, qspLiftClock, qspEmbed, mul_ite, ite_mul,
    Finset.sum_ite_irrel, eq_comm]
  by_cases hk : k = e j <;> simp [hk]

def qspAt {n : Nat} (gs : List (qspGate n)) (t : Nat) : qspGate n :=
  gs[t]?.getD .idle

def qspPrefix {n : Nat} (gs : List (qspGate n)) : Nat → qspMat n
  | 0 => 1
  | t + 1 => qspGateMatrix (qspAt gs t) * qspPrefix gs t

theorem qspPrefix_cons {n : Nat} (g : qspGate n) (gs : List (qspGate n)) (t : Nat) :
    qspPrefix (g :: gs) (t + 1) = qspPrefix gs t * qspGateMatrix g := by
  induction t with
  | zero => simp [qspPrefix, qspAt]
  | succ t ih =>
    change qspGateMatrix (qspAt (g :: gs) (t + 1)) * qspPrefix (g :: gs) (t + 1) =
      (qspGateMatrix (qspAt gs t) * qspPrefix gs t) * qspGateMatrix g
    rw [ih]
    simp [qspAt, Matrix.mul_assoc]

theorem qspPrefix_full {n : Nat} (gs : List (qspGate n)) :
    qspPrefix gs gs.length = qspListMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.length_cons, qspPrefix_cons, ih]; rfl

def qspStep {n : Nat} (gs : List (qspGate n)) (T : Nat) :
    Matrix (qspSpace n T) (qspSpace n T) ℂ :=
  qtm14PermMatrix (qspLiftClock n T (qtc15ClockEquiv T)) *
    qspBlock n T (fun j => qspGateMatrix (qspAt gs j.val))

theorem qspStep_unitary {n : Nat} (gs : List (qspGate n)) (T : Nat) :
    (qspStep gs T).conjTranspose * qspStep gs T = 1 ∧
      qspStep gs T * (qspStep gs T).conjTranspose = 1 := by
  have hb := qspBlock_unitary n T (fun j => qspGateMatrix (qspAt gs j.val))
    (fun j => qspGate_unitary (qspAt gs j.val))
  exact qtm14Unitary_product _ _ (qtm14PermMatrix_left _) (qtm14PermMatrix_right _) hb.1 hb.2

theorem qspStep_embed {n : Nat} (gs : List (qspGate n)) (T : Nat)
    (j : Fin (T + 1)) (v : qspBits n → ℂ) :
    (qspStep gs T).mulVec (qspEmbed n T j v) =
      qspEmbed n T (qtc15Next T j) ((qspGateMatrix (qspAt gs j.val)).mulVec v) := by
  rw [qspStep, ← Matrix.mulVec_mulVec, qspBlock_embed, qspLift_embed]; rfl

theorem qspStep_reverse {n : Nat} (gs : List (qspGate n)) (T : Nat)
    (j : Fin (T + 1)) (v : qspBits n → ℂ) :
    (qspStep gs T).conjTranspose.mulVec (qspEmbed n T j v) =
      qspEmbed n T (qtc15Prev T j)
        ((qspGateMatrix (qspAt gs (qtc15Prev T j).val)).conjTranspose.mulVec v) := by
  let G := qspGateMatrix (qspAt gs (qtc15Prev T j).val)
  have hf : (qspStep gs T).mulVec
      (qspEmbed n T (qtc15Prev T j) (G.conjTranspose.mulVec v)) = qspEmbed n T j v := by
    rw [qspStep_embed, qtc15Next_prev, Matrix.mulVec_mulVec,
      (qspGate_unitary (qspAt gs (qtc15Prev T j).val)).2, Matrix.one_mulVec]
  rw [← hf, Matrix.mulVec_mulVec, (qspStep_unitary gs T).1, Matrix.one_mulVec]

theorem qspDelay_step {n : Nat} (gs : List (qspGate n)) (T : Nat) (j : Fin (T + 1))
    (h : qspAt gs j.val = .idle) (v : qspBits n → ℂ) :
    (qspStep gs T).mulVec (qspEmbed n T j v) = qspEmbed n T (qtc15Next T j) v := by
  rw [qspStep_embed, h]
  simp [qspGateMatrix]

theorem qspPower_prefix {n : Nat} (gs : List (qspGate n)) (T t : Nat)
    (ht : t ≤ T) (v : qspBits n → ℂ) :
    ((qspStep gs T) ^ t).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨t, by omega⟩ ((qspPrefix gs t).mulVec v) := by
  revert ht
  induction t with
  | zero => intro ht; simp [qspPrefix]
  | succ t ih =>
    intro ht
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), qspStep_embed,
      qtc15Next_before T t (by omega), qspPrefix, ← Matrix.mulVec_mulVec]

/-- Full vector equality, including all zero amplitudes outside the common clock. -/
theorem qspSource_power {n : Nat} (p : qspSource n) (v : qspBits n → ℂ) :
    ((qspStep (qspCompile p) (qspTime p)) ^ qspTime p).mulVec
        (qspEmbed n (qspTime p) ⟨0, by omega⟩ v) =
      qspEmbed n (qspTime p) ⟨qspTime p, by omega⟩ ((qspDenote p).mulVec v) := by
  have h : qspPrefix (qspCompile p) (qspTime p) = qspDenote p := by
    rw [← qspCompile_length p, qspPrefix_full, qspCompile_denote]
  simpa only [h] using qspPower_prefix (qspCompile p) (qspTime p) (qspTime p) (Nat.le_refl _) v

def qspClockMatrix (n T : Nat) : Matrix (qspSpace n T) (qspSpace n T) ℂ :=
  qtm14PermMatrix (qspLiftClock n T (qtc15ClockEquiv T))

theorem qspPrefix_nil (n t : Nat) : qspPrefix ([] : List (qspGate n)) t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [qspPrefix, qspAt, qspGateMatrix, ih]

theorem qspClock_power (n T t : Nat) (ht : t ≤ T) (v : qspBits n → ℂ) :
    ((qspClockMatrix n T) ^ t).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨t, by omega⟩ v := by
  simpa [qspStep, qspAt, qspGateMatrix, qspBlock_one, qspPrefix_nil, qspClockMatrix] using
    qspPower_prefix ([] : List (qspGate n)) T t ht v

/-- An implemented reset: t repetitions of the inverse clock-only permutation. -/
def qspResetMatrix (n T t : Nat) : Matrix (qspSpace n T) (qspSpace n T) ℂ :=
  ((qspClockMatrix n T) ^ t).conjTranspose

theorem qspReset_zero (n T : Nat) : qspResetMatrix n T 0 = 1 := by
  simp [qspResetMatrix]

theorem qspReset_succ (n T t : Nat) :
    qspResetMatrix n T (t + 1) = qspResetMatrix n T t * (qspClockMatrix n T).conjTranspose := by
  simp only [qspResetMatrix, pow_succ', Matrix.conjTranspose_mul]

theorem qspReset_unitary (n T t : Nat) :
    (qspResetMatrix n T t).conjTranspose * qspResetMatrix n T t = 1 ∧
      qspResetMatrix n T t * (qspResetMatrix n T t).conjTranspose = 1 := by
  have hp := qtc15Unitary_pow (qspClockMatrix n T)
    ⟨qtm14PermMatrix_left _, qtm14PermMatrix_right _⟩ t
  simpa [qspResetMatrix] using And.intro hp.2 hp.1

theorem qspReset_embed (n T t : Nat) (ht : t ≤ T) (v : qspBits n → ℂ) :
    (qspResetMatrix n T t).mulVec (qspEmbed n T ⟨t, by omega⟩ v) =
      qspEmbed n T ⟨0, by omega⟩ v := by
  have hp := qtc15Unitary_pow (qspClockMatrix n T)
    ⟨qtm14PermMatrix_left _, qtm14PermMatrix_right _⟩ t
  rw [← qspClock_power n T t ht v, qspResetMatrix, Matrix.mulVec_mulVec,
    hp.1, Matrix.one_mulVec]

/-- Works for any shared capacity T, so separately compiled programs can reuse a clock. -/
def qspClean {n : Nat} (p : qspSource n) (T : Nat) :
    Matrix (qspSpace n T) (qspSpace n T) ℂ :=
  qspResetMatrix n T (qspTime p) * (qspStep (qspCompile p) T) ^ qspTime p

theorem qspClean_power {n : Nat} (p : qspSource n) (T : Nat)
    (hT : qspTime p ≤ T) (v : qspBits n → ℂ) :
    (qspClean p T).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨0, by omega⟩ ((qspDenote p).mulVec v) := by
  have hp : qspPrefix (qspCompile p) (qspTime p) = qspDenote p := by
    rw [← qspCompile_length p, qspPrefix_full, qspCompile_denote]
  rw [qspClean, ← Matrix.mulVec_mulVec, qspPower_prefix _ _ _ hT, hp, qspReset_embed n T _ hT]

theorem qspClean_unitary {n : Nat} (p : qspSource n) (T : Nat) :
    (qspClean p T).conjTranspose * qspClean p T = 1 ∧
      qspClean p T * (qspClean p T).conjTranspose = 1 := by
  have hp := qtc15Unitary_pow _ (qspStep_unitary (qspCompile p) T) (qspTime p)
  exact qtm14Unitary_product _ _ (qspReset_unitary n T (qspTime p)).1
    (qspReset_unitary n T (qspTime p)).2 hp.1 hp.2

theorem qspClean_reverse {n : Nat} (p : qspSource n) (T : Nat)
    (hT : qspTime p ≤ T) (v : qspBits n → ℂ) :
    (qspClean p T).conjTranspose.mulVec
        (qspEmbed n T ⟨0, by omega⟩ ((qspDenote p).mulVec v)) =
      qspEmbed n T ⟨0, by omega⟩ v := by
  rw [← qspClean_power p T hT v, Matrix.mulVec_mulVec, (qspClean_unitary p T).1,
    Matrix.one_mulVec]

/-- Two independent compilations, two implemented resets, one reused clean clock. -/
theorem qspClean_compose {n : Nat} (p q : qspSource n) (T : Nat)
    (hp : qspTime p ≤ T) (hq : qspTime q ≤ T) (v : qspBits n → ℂ) :
    (qspClean q T * qspClean p T).mulVec (qspEmbed n T ⟨0, by omega⟩ v) =
      qspEmbed n T ⟨0, by omega⟩ ((qspDenote (.seq p q)).mulVec v) := by
  rw [← Matrix.mulVec_mulVec, qspClean_power p T hp, qspClean_power q T hq]
  simp only [qspDenote, Matrix.mulVec_mulVec]

theorem qspFinite_superposition {n : Nat} {ι : Type} (p : qspSource n) (T : Nat)
    (hT : qspTime p ≤ T) (S : Finset ι) (a : ι → ℂ) (v : ι → qspBits n → ℂ) :
    (qspClean p T).mulVec (qspEmbed n T ⟨0, by omega⟩ (∑ i ∈ S, a i • v i)) =
      qspEmbed n T ⟨0, by omega⟩ (∑ i ∈ S, a i • (qspDenote p).mulVec (v i)) := by
  rw [qspClean_power p T hT]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]

end
end Gat
end TreeCalculus
