/-
# Label-preserving isometry channels for finite kernels

**`qto14Dilation_channel_isometry`** proves that the displayed success and
failure columns form an actual isometry into their disjoint sum.
**`qto14Dilation_success`** recovers exactly the original operator by the
success projection. **`qto14Partial_dilation`** retains failed classical
inputs as their own basis labels. **`qto14Dilation_seq`** composes channels
with disjoint first-stage and second-stage failure types; no common failure
flag is substituted for their labels.

Not proved here. Primitive quantum channels and guarded tri/rot channels
are separate constructions; this algebraic module asserts no isometry
for a bare failure-forgetting quantum denotation.
-/
import TreeCalculusMathlib.QTreeOperatorsClassicalKernel
import Mathlib.Tactic.Abel

namespace TreeCalculus
namespace Gat

@[simp] theorem qto14Zero_dagger (α β : Type) :
    qto14Dagger (qto14Zero α β) = qto14Zero β α := by
  apply qto14Kernel_ext
  intro x
  rfl

@[simp] theorem qto14Zero_action (α β : Type) :
    qto14Action (qto14Zero α β) = 0 := by
  apply Finsupp.lhom_ext
  intro x z
  simp [qto14Zero]

theorem qto14SumVec_smul {α β : Type} (z : ℂ) (v : qto14Vec α) (w : qto14Vec β) :
    Finsupp.sumElim (z • v) (z • w) = z • Finsupp.sumElim v w := by
  ext x
  cases x <;> simp [Finsupp.sumElim_apply]

theorem qto14SumVec_decompose {α β : Type} (v : qto14Vec α) (w : qto14Vec β) :
    Finsupp.sumElim v w = Finsupp.sumElim v 0 + Finsupp.sumElim 0 w := by
  ext x
  cases x <;> simp [Finsupp.sumElim_apply]

/-- Separate success and failure outputs, with finite rows in both summands. -/
noncomputable def qto14Stack {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ) :
    qto14Kernel α (β ⊕ γ) where
  column := fun x => Finsupp.sumElim (U.column x) (F.column x)
  row := Sum.elim U.row F.row
  hermitian := by
    intro x y
    cases y <;> simp [Finsupp.sumElim_apply, U.hermitian, F.hermitian]

theorem qto14Stack_apply {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ)
    (v : qto14Vec α) :
    qto14Action (qto14Stack U F) v =
      Finsupp.sumElim (qto14Action U v) (qto14Action F v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, Finsupp.sumElim_add]
  | single x z => simp [qto14Stack, qto14SumVec_smul]

theorem qto14Stack_dagger_inl {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ)
    (v : qto14Vec β) :
    qto14Action (qto14Dagger (qto14Stack U F)) (Finsupp.sumElim v 0) =
      qto14Action (qto14Dagger U) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    have he : Finsupp.sumElim (v + w) (0 : qto14Vec γ) =
        Finsupp.sumElim v 0 + Finsupp.sumElim w 0 := by
      simpa using Finsupp.sumElim_add v w (0 : qto14Vec γ) 0
    rw [he, map_add, hv, hw, map_add]
  | single x z => simp [qto14Stack, qto14Dagger]

theorem qto14Stack_dagger_inr {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ)
    (w : qto14Vec γ) :
    qto14Action (qto14Dagger (qto14Stack U F)) (Finsupp.sumElim 0 w) =
      qto14Action (qto14Dagger F) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    have he : Finsupp.sumElim (0 : qto14Vec β) (v + w) =
        Finsupp.sumElim 0 v + Finsupp.sumElim 0 w := by
      simpa using Finsupp.sumElim_add (0 : qto14Vec β) 0 v w
    rw [he, map_add, hv, hw, map_add]
  | single x z => simp [qto14Stack, qto14Dagger]

theorem qto14Stack_dagger_apply {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ)
    (v : qto14Vec β) (w : qto14Vec γ) :
    qto14Action (qto14Dagger (qto14Stack U F)) (Finsupp.sumElim v w) =
      qto14Action (qto14Dagger U) v + qto14Action (qto14Dagger F) w := by
  rw [qto14SumVec_decompose, map_add, qto14Stack_dagger_inl, qto14Stack_dagger_inr]

theorem qto14Stack_gram {α β γ : Type} (U : qto14Kernel α β) (F : qto14Kernel α γ) :
    (qto14Action (qto14Dagger (qto14Stack U F))).comp (qto14Action (qto14Stack U F)) =
      (qto14Action (qto14Dagger U)).comp (qto14Action U) +
        (qto14Action (qto14Dagger F)).comp (qto14Action F) := by
  apply LinearMap.ext
  intro v
  change qto14Action (qto14Dagger (qto14Stack U F)) (qto14Action (qto14Stack U F) v) =
    qto14Action (qto14Dagger U) (qto14Action U v) +
      qto14Action (qto14Dagger F) (qto14Action F v)
  rw [qto14Stack_apply, qto14Stack_dagger_apply]

/-- A concrete failure kernel and its finite-vector norm-completion identity. -/
structure qto14Dilation {α β : Type} (U : qto14Kernel α β) (F : Type) where
  failure : qto14Kernel α F
  gram : (qto14Action (qto14Dagger U)).comp (qto14Action U) +
    (qto14Action (qto14Dagger failure)).comp (qto14Action failure) = 1

noncomputable def qto14Dilation_channel {α β F : Type} {U : qto14Kernel α β}
    (d : qto14Dilation U F) : qto14Kernel α (β ⊕ F) := qto14Stack U d.failure

/-- **The channel is an actual finite-row/column isometry, including its failure amplitudes.** -/
theorem qto14Dilation_channel_isometry {α β F : Type} {U : qto14Kernel α β}
    (d : qto14Dilation U F) :
    (qto14Action (qto14Dagger (qto14Dilation_channel d))).comp
      (qto14Action (qto14Dilation_channel d)) = 1 := by
  rw [qto14Dilation_channel, qto14Stack_gram]
  exact d.gram

/-- The algebraic channel identity preserves the actual finite Hermitian pairing. -/
theorem qto14Dilation_pairing {α β F : Type} {U : qto14Kernel α β}
    (d : qto14Dilation U F) (v w : qto14Vec α) :
    qto14Pairing (qto14Action (qto14Dilation_channel d) v)
      (qto14Action (qto14Dilation_channel d) w) = qto14Pairing v w := by
  rw [qto14Pairing_law]
  have h := LinearMap.congr_fun (qto14Dilation_channel_isometry d) w
  change qto14Action (qto14Dagger (qto14Dilation_channel d))
    (qto14Action (qto14Dilation_channel d) w) = w at h
  rw [h]

@[simp] theorem qto14Identity_dagger (α : Type) :
    qto14Dagger (qto14Identity α) = qto14Identity α := by
  apply qto14Kernel_ext
  intro x
  rfl

/-- The actual basis projection onto the success summand. -/
noncomputable def qto14TakeSuccess (β F : Type) : qto14Kernel (β ⊕ F) β :=
  qto14Dagger (qto14Stack (qto14Identity β) (qto14Zero β F))

theorem qto14TakeSuccess_apply {β F : Type} (v : qto14Vec β) (w : qto14Vec F) :
    qto14Action (qto14TakeSuccess β F) (Finsupp.sumElim v w) = v := by
  rw [qto14TakeSuccess, qto14Stack_dagger_apply]
  simp

/-- **Forgetting all labelled failures recovers exactly the original success operator.** -/
theorem qto14Dilation_success {α β F : Type} {U : qto14Kernel α β}
    (d : qto14Dilation U F) :
    qto14Comp (qto14TakeSuccess β F) (qto14Dilation_channel d) = U := by
  apply qto14Kernel_ext
  intro x
  exact qto14TakeSuccess_apply (U.column x) (d.failure.column x)

/-- A failed classical input is retained verbatim, with one distinct label per input. -/
noncomputable def qto14Partial_dilation {α β : Type} (f : qto14Partial α β) :
    qto14Dilation (qto14PartialKernel f) α where
  failure := qto14Projection (fun x => f.forward x = none)
  gram := by
    classical
    apply Finsupp.lhom_ext
    intro x z
    cases hx : f.forward x with
    | none =>
      simp [qto14PartialKernel, qto14Dagger, qto14PartialColumn, qto14Projection, hx]
    | some y =>
      have hy := (f.inverse x y).mp hx
      simp [qto14PartialKernel, qto14Dagger, qto14PartialColumn, qto14Projection, hx, hy]

/-- **Sequence retains separate first-stage and second-stage failure labels.** -/
noncomputable def qto14Dilation_seq {α β γ FA FB : Type}
    {A : qto14Kernel α β} {B : qto14Kernel β γ}
    (a : qto14Dilation A FA) (b : qto14Dilation B FB) :
    qto14Dilation (qto14Comp B A) (FA ⊕ FB) where
  failure := qto14Stack a.failure (qto14Comp b.failure A)
  gram := by
    rw [qto14Dagger_comp, qto14Action_comp, qto14Action_comp, qto14Stack_gram,
      qto14Dagger_comp, qto14Action_comp, qto14Action_comp]
    calc
      _ = (qto14Action (qto14Dagger A)).comp
          (((qto14Action (qto14Dagger B)).comp (qto14Action B) +
            (qto14Action (qto14Dagger b.failure)).comp (qto14Action b.failure)).comp
              (qto14Action A)) +
          (qto14Action (qto14Dagger a.failure)).comp (qto14Action a.failure) := by
        simp only [LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.add_comp]
        abel
      _ = 1 := by
        rw [b.gram]
        change (qto14Action (qto14Dagger A)).comp (qto14Action A) +
          (qto14Action (qto14Dagger a.failure)).comp (qto14Action a.failure) = 1
        exact a.gram

/-- Independent action on two disjoint tagged basis sets. -/
noncomputable def qto14Block {α β γ δ : Type}
    (U : qto14Kernel α β) (V : qto14Kernel γ δ) : qto14Kernel (α ⊕ γ) (β ⊕ δ) where
  column := Sum.elim (fun x => Finsupp.sumElim (U.column x) 0)
    (fun x => Finsupp.sumElim 0 (V.column x))
  row := Sum.elim (fun y => Finsupp.sumElim (U.row y) 0)
    (fun y => Finsupp.sumElim 0 (V.row y))
  hermitian := by
    intro x y
    cases x <;> cases y <;> simp [Finsupp.sumElim_apply, U.hermitian, V.hermitian]

@[simp] theorem qto14Block_dagger {α β γ δ : Type}
    (U : qto14Kernel α β) (V : qto14Kernel γ δ) :
    qto14Dagger (qto14Block U V) = qto14Block (qto14Dagger U) (qto14Dagger V) := by
  apply qto14Kernel_ext
  intro x
  cases x <;> rfl

theorem qto14Block_inl {α β γ δ : Type} (U : qto14Kernel α β) (V : qto14Kernel γ δ)
    (v : qto14Vec α) :
    qto14Action (qto14Block U V) (Finsupp.sumElim v 0) =
      Finsupp.sumElim (qto14Action U v) 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    have hi : Finsupp.sumElim (v + w) (0 : qto14Vec γ) =
        Finsupp.sumElim v 0 + Finsupp.sumElim w 0 := by
      simpa using Finsupp.sumElim_add v w (0 : qto14Vec γ) 0
    rw [hi, map_add, hv, hw, map_add]
    simpa using (Finsupp.sumElim_add (qto14Action U v) (qto14Action U w)
      (0 : qto14Vec δ) 0).symm
  | single x z =>
    simp only [Finsupp.sumElim_single_zero, qto14Action_single]
    change z • Finsupp.sumElim (U.column x) 0 = Finsupp.sumElim (z • U.column x) 0
    simpa using (qto14SumVec_smul z (U.column x) (0 : qto14Vec δ)).symm

theorem qto14Block_inr {α β γ δ : Type} (U : qto14Kernel α β) (V : qto14Kernel γ δ)
    (v : qto14Vec γ) :
    qto14Action (qto14Block U V) (Finsupp.sumElim 0 v) =
      Finsupp.sumElim 0 (qto14Action V v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    have hi : Finsupp.sumElim (0 : qto14Vec α) (v + w) =
        Finsupp.sumElim 0 v + Finsupp.sumElim 0 w := by
      simpa using Finsupp.sumElim_add (0 : qto14Vec α) 0 v w
    rw [hi, map_add, hv, hw, map_add]
    simpa using (Finsupp.sumElim_add (0 : qto14Vec β) 0
      (qto14Action V v) (qto14Action V w)).symm
  | single x z =>
    simp only [Finsupp.sumElim_zero_single, qto14Action_single]
    change z • Finsupp.sumElim 0 (V.column x) = Finsupp.sumElim 0 (z • V.column x)
    simpa using (qto14SumVec_smul z (0 : qto14Vec β) (V.column x)).symm

/-- Tagged arms keep disjoint success components and disjoint internal failures. -/
noncomputable def qto14Dilation_block {α β γ δ FA FB : Type}
    {A : qto14Kernel α β} {B : qto14Kernel γ δ}
    (a : qto14Dilation A FA) (b : qto14Dilation B FB) :
    qto14Dilation (qto14Block A B) (FA ⊕ FB) where
  failure := qto14Block a.failure b.failure
  gram := by
    apply Finsupp.lhom_ext
    intro x z
    cases x with
    | inl x =>
      rw [← Finsupp.sumElim_single_zero]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, qto14Block_dagger,
        qto14Block_inl]
      have ha := LinearMap.congr_fun a.gram (Finsupp.single x z)
      change _ + _ = Finsupp.sumElim (Finsupp.single x z) 0
      rw [← Finsupp.sumElim_add]
      simpa using congrArg (fun v => Finsupp.sumElim v (0 : qto14Vec γ)) ha
    | inr x =>
      rw [← Finsupp.sumElim_zero_single]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, qto14Block_dagger,
        qto14Block_inr]
      have hb := LinearMap.congr_fun b.gram (Finsupp.single x z)
      change _ + _ = Finsupp.sumElim 0 (Finsupp.single x z)
      rw [← Finsupp.sumElim_add]
      simpa using congrArg (fun v => Finsupp.sumElim (0 : qto14Vec α) v) hb

end Gat
end TreeCalculus
