/-
# A finite labelled dilation of the actual contracting root-tri

Seven explicit tree inputs cover malformed entry, each malformed arm, and
both genuine qubit ports. The finite channel retains entry/arm/exit sites
and the failed value. Its success projection is the existing tree source;
the complete channel is an isometry, including the malformed inputs.

Not proved here. This finite closed family does not cover arbitrary trees,
loops or eval. Success is not renormalized or asserted unitary. The full
old infinite-tree dilation is not identified with this finite completion;
the success operator and the distinct existing failure labels are bridged.
-/
import TreeCalculusMathlib.QTreeSyncPushTree
import TreeCalculusMathlib.QTreeOperatorsDilationExamples
import Mathlib.Data.Fintype.Sum

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

abbrev qspRaw := Fin 7
abbrev qspFailure := Fin 7 × qspRaw
abbrev qspRawOut := qspRaw ⊕ qspFailure

/-- 0/1 fail entry; 2/3/4 fail respectively in the leaf/stem/fork arm;
5/6 are valid ports. The root images of valid ports remain in this family. -/
def qspRawCode (x : qspRaw) : Tree :=
  if x = 0 then .leaf
  else if x = 1 then .stem .leaf
  else if x = 2 then .fork .leaf .leaf
  else if x = 3 then .fork (.stem .leaf) .leaf
  else if x = 4 then .fork (.fork (.stem .leaf) .leaf) .leaf
  else if x = 5 then qto14Port false .leaf else qto14Port true .leaf

@[reducible] def qspRawPort (x : qspRaw) : Prop := x = 5 ∨ x = 6

/-- Site numbering: entry, arm0, arm1, arm2, exit0, exit1, exit2. -/
def qspFailurePartner (x : qspRaw) : qspFailure :=
  if x = 0 then (0, 0)
  else if x = 1 then (0, 1)
  else if x = 2 then (1, 2)
  else if x = 3 then (2, 3)
  else if x = 4 then (3, 4)
  else if x = 5 then (6, 6) else (5, 5)

theorem qspRawCode_injective : Function.Injective qspRawCode := by decide
theorem qspFailurePartner_injective : Function.Injective qspFailurePartner := by decide

def qspFailureTree (f : qspFailure) : qto14RootTriFailure :=
  if f.1 = 0 then qto14RootTriEntryLabel (qspRawCode f.2)
  else if f.1 = 1 then qto14RootTriArm0Label (qspRawCode f.2)
  else if f.1 = 2 then qto14RootTriArm1Label (qspRawCode f.2)
  else if f.1 = 3 then qto14RootTriArm2Label (qspRawCode f.2)
  else if f.1 = 4 then qto14RootTriExitLabel 0 (qspRawCode f.2)
  else if f.1 = 5 then qto14RootTriExitLabel 1 (qspRawCode f.2)
  else qto14RootTriExitLabel 2 (qspRawCode f.2)

/-- No entry, arm, exit, or failed-value sector is silently identified. -/
theorem qspFailureTree_injective : Function.Injective qspFailureTree := by decide

def qspRawSuccess : Matrix qspRaw qspRaw ℂ :=
  fun y x => if y = x then if qspRawPort x then qto14A else 0 else 0

def qspRawChannel : Matrix qspRawOut qspRaw ℂ :=
  fun y x => match y with
    | .inl z => qspRawSuccess z x
    | .inr f => if f = qspFailurePartner x then if qspRawPort x then qto14B else 1 else 0

theorem qspRawChannel_success (y x : qspRaw) :
    qspRawChannel (.inl y) x = qspRawSuccess y x := rfl

theorem qspRawChannel_isometry : qspRawChannel.conjTranspose * qspRawChannel = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  -- Each column has at most one nonzero row in each output sector.
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (qspFailurePartner x) (Finset.mem_univ _)]
  · by_cases h : x = y
    · subst y
      by_cases hp : qspRawPort x <;>
        simp [Matrix.conjTranspose_apply, qspRawChannel, qspRawSuccess, hp]
      apply Complex.ext <;>
        norm_num [qto14A, qto14B, Complex.mul_re, Complex.mul_im, Complex.div_re,
          Complex.div_im, Complex.star_def]
    · simp [Matrix.conjTranspose_apply, qspRawChannel,
        qspRawSuccess, qspFailurePartner_injective.eq_iff, h]
  all_goals
    intro z _ hz
    simp [Matrix.conjTranspose_apply, qspRawChannel, qspRawSuccess, hz]

theorem qspRawChannel_reverse (v : qspRaw → ℂ) :
    qspRawChannel.conjTranspose.mulVec (qspRawChannel.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, qspRawChannel_isometry, Matrix.one_mulVec]

/-- Actual guarded source semantics, including failed malformed inputs. -/
theorem qspRawSuccess_tree (x : qspRaw) :
    qto14Action (qto14Denote qto14TriRootProg) (Finsupp.single (qspRawCode x) 1) =
      ∑ y, qspRawSuccess y x • Finsupp.single (qspRawCode y) 1 := by
  classical
  change qto14Action qto14TriRoot _ = _
  rw [qto14TriRoot_eq, qto14Action_scale, LinearMap.smul_apply, qto14Projection_basis]
  fin_cases x <;>
    simp [qspRawSuccess, qspRawPort, qspRawCode, qto14Q, qto14Unport,
      qto14Bit, qto14Port]

theorem qspRawSuccess_gram :
    qspRawSuccess.conjTranspose * qspRawSuccess =
      (1 / 2 : ℂ) • Matrix.diagonal (fun x : qspRaw => if qspRawPort x then 1 else 0) := by
  have hd : qspRawSuccess = Matrix.diagonal (fun x => if qspRawPort x then qto14A else 0) := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.diagonal, qspRawSuccess, h]
  rw [hd]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hp : qspRawPort x <;> simp [hp]
    apply Complex.ext <;>
      norm_num [qto14A, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.star_def]
  · simp [Matrix.diagonal, h]

theorem qspRawSuccess_not_isometry : qspRawSuccess.conjTranspose * qspRawSuccess ≠ 1 := by
  intro h
  have he := congrArg (fun M : Matrix qspRaw qspRaw ℂ => M 5 5) h
  rw [qspRawSuccess_gram] at he
  norm_num [Matrix.diagonal, qspRawPort] at he

/-- The bad entry and all three bad arm cases are nonempty actual finite inputs. -/
theorem qspRaw_failure_controls :
    qspRawChannel (.inr (0, 0)) 0 = 1 ∧
      qspRawChannel (.inr (0, 1)) 1 = 1 ∧
      qspRawChannel (.inr (1, 2)) 2 = 1 ∧
      qspRawChannel (.inr (2, 3)) 3 = 1 ∧
      qspRawChannel (.inr (3, 4)) 4 = 1 ∧
      qspRawChannel (.inr (6, 6)) 5 = qto14B ∧
      qspRawChannel (.inr (5, 5)) 6 = qto14B := by
  simp [qspRawChannel, qspRawPort, qspFailurePartner]

def qspRawOutCode : qspRawOut → Tree
  | .inl x => .fork .leaf (qspRawCode x)
  | .inr (site, x) => .fork (.stem (qtc15Unary site.val)) (qspRawCode x)

theorem qspRawOutCode_injective : Function.Injective qspRawOutCode := by decide

theorem qspRawOut_bound : ∀ x : qspRawOut, (qspRawOutCode x).size ≤ 15 := by decide

theorem qspRaw_dimensions : Fintype.card qspRaw = 7 ∧ Fintype.card qspRawOut = 56 := by decide

/-- Two successive contractions keep stage0 and stage1 failure histories separate. -/
abbrev qspTwoFailure := (Bool × Fin 7) × qspRaw
abbrev qspTwoOut := qspRaw ⊕ qspTwoFailure

def qspTwoChannel : Matrix qspTwoOut qspRaw ℂ :=
  fun y x => match y with
    | .inl z => if z = x then if qspRawPort x then qto14A * qto14A else 0 else 0
    | .inr ((stage, site), z) =>
      if stage then if qspRawPort x then qto14A * qspRawChannel (.inr (site, z)) x else 0
      else qspRawChannel (.inr (site, z)) x

theorem qspTwoChannel_isometry : qspTwoChannel.conjTranspose * qspTwoChannel = 1 := by
  have split (f : qspTwoFailure → ℂ) :
      (∑ z, f z) = (∑ z : qspFailure, f ((true, z.1), z.2)) +
        ∑ z : qspFailure, f ((false, z.1), z.2) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, split]
  -- Each column has at most one nonzero row in each output sector.
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (qspFailurePartner x) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (qspFailurePartner x) (Finset.mem_univ _)]
  · by_cases h : x = y
    · subst y
      by_cases hp : qspRawPort x <;>
        simp [Matrix.conjTranspose_apply, qspTwoChannel, qspRawChannel, hp]
      apply Complex.ext <;>
        norm_num [qto14A, qto14B, Complex.mul_re, Complex.mul_im, Complex.div_re,
          Complex.div_im, Complex.star_def]
    · simp [Matrix.conjTranspose_apply, qspTwoChannel, qspRawChannel,
        qspFailurePartner_injective.eq_iff, h]
  all_goals
    intro z _ hz
    simp [Matrix.conjTranspose_apply, qspTwoChannel, qspRawChannel, hz]

theorem qspTwoChannel_success (y x : qspRaw) :
    qspTwoChannel (.inl y) x = (qspRawSuccess * qspRawSuccess) y x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · by_cases hp : qspRawPort x <;> by_cases h : y = x <;>
      simp [qspTwoChannel, qspRawSuccess, hp, h]
  · intro z _ hz
    simp [qspRawSuccess, hz]

theorem qspTwoChannel_first_failure (f : qspFailure) (x : qspRaw) :
    qspTwoChannel (.inr ((false, f.1), f.2)) x = qspRawChannel (.inr f) x := rfl

/-- The second-stage failures are fed exactly the first stage's success,
while first-stage failures above are carried through unchanged. -/
theorem qspTwoChannel_second_failure (f : qspFailure) (x : qspRaw) :
    qspTwoChannel (.inr ((true, f.1), f.2)) x =
      (Matrix.of (fun g y => qspRawChannel (.inr g) y) * qspRawSuccess) f x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · by_cases hp : qspRawPort x <;> simp [qspTwoChannel, qspRawSuccess, hp, mul_comm]
  · intro z _ hz
    simp [qspRawSuccess, hz]

theorem qspTwoChannel_success_gram :
    (qspRawSuccess * qspRawSuccess).conjTranspose * (qspRawSuccess * qspRawSuccess) =
      (1 / 4 : ℂ) • Matrix.diagonal (fun x : qspRaw => if qspRawPort x then 1 else 0) := by
  have hd : qspRawSuccess = Matrix.diagonal (fun x => if qspRawPort x then qto14A else 0) := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.diagonal, qspRawSuccess, h]
  rw [hd]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hp : qspRawPort x <;> simp [hp]
    apply Complex.ext <;>
      norm_num [qto14A, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.star_def]
  · simp [Matrix.diagonal, h]

theorem qspTwoChannel_stages (v : qspRaw → ℂ) :
    (qspTwoChannel.mulVec v) (.inr ((false, 6), 6)) = qto14B * v 5 ∧
      (qspTwoChannel.mulVec v) (.inr ((true, 6), 6)) = qto14A * qto14B * v 5 := by
  simp [qspTwoChannel, qspRawChannel, qspFailurePartner, qspRawPort,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_assoc]

theorem qspTwoChannel_dimension : Fintype.card qspTwoOut = 105 := by decide

/-- The stage bit is retained in the actual finite encoding, rather than
compressing the two orthogonal histories into the same failure flag. -/
def qspTwoOutCode : qspTwoOut → Tree
  | .inl x => .fork .leaf (qspRawCode x)
  | .inr ((stage, site), x) =>
    .fork (.fork (qspBit stage) (.stem (qtc15Unary site.val))) (qspRawCode x)

theorem qspTwoOutCode_injective : Function.Injective qspTwoOutCode := by decide

theorem qspTwoOutCode_bound : ∀ x : qspTwoOut, (qspTwoOutCode x).size ≤ 19 := by decide

def qspTwoOutStrand (x : qspTwoOut) : Fin 38 → Bool :=
  qtcEnc 19 ⟨qspTwoOutCode x, qspTwoOutCode_bound x⟩

theorem qspTwoOutStrand_injective : Function.Injective qspTwoOutStrand := by
  intro x y h
  exact qspTwoOutCode_injective (congrArg Subtype.val
    (qtcEnc_injective 19 ⟨qspTwoOutCode x, qspTwoOutCode_bound x⟩
      ⟨qspTwoOutCode y, qspTwoOutCode_bound y⟩ h))

end
end Gat
end TreeCalculus
