/-
# Full-ground nonvacuity and the boundary of permitted observation

**`irs14FullBooleans_distinct`** and **`irs14FullNumerals_distinct`** retain
separate ground observations. **`irs14FullBeta_quoted_distinct`** distinguishes
quotations of beta-related functions with an allowed application-only code
observer, rejecting box congruence. **`irs14FullModalFix_seven`** executes a
fixed point that uses its diagonal code and a captured free modal parameter.
The source fix equation is instantiated at Nat, function, product and box
results, with bodies that actually use the diagonal through let-box.

Not proved here. These examples do not imply categorical exposure/naturality,
or preservation of the previous executable-tree equality primitive.
-/
import TreeCalculus.IntRecSourceFullEquations
import TreeCalculus.IntRecSourceFullAdequacy

namespace TreeCalculus

open Tree

theorem irs14FullBooleans_distinct :
    ¬ irs14FullObsEq irs14FullC [] [] .tru .fls .bool := by
  intro h
  have he := (h .bool .bool .hole (fun _ => .leaf) .leaf tt).mp (irs14Full_tru _ _)
  exact (by decide : tt ≠ ff) (he.det (irs14Full_fls _ _))

theorem irs14FullNumerals_distinct :
    ¬ irs14FullObsEq irs14FullC [] [] (.numeral 0) (.numeral 1) .nat := by
  intro h
  have he := (h .nat .nat .hole (fun _ => .leaf) .leaf (num 0)).mp (irs14Full_numeral _ _ 0)
  have hn := (irs14Num_eq 0 1).mp (he.det (irs14Full_numeral _ _ 1))
  omega

def irs14FullBetaL : irs14Tm :=
  .app (.lam (.arr .bool .bool) (.v 0)) (.lam .bool (.v 0))

def irs14FullBetaR : irs14Tm := .lam .bool (.v 0)

theorem irs14FullBeta_typed :
    irs14Has [] [] irs14FullBetaL (.arr .bool .bool) ∧
    irs14Has [] [] irs14FullBetaR (.arr .bool .bool) :=
  ⟨.app (.lam (.v rfl)) (.lam (.v rfl)), .lam (.v rfl)⟩

theorem irs14FullBeta_equation :
    irs14FullEq [] [] irs14FullBetaL irs14FullBetaR (.arr .bool .bool) :=
  .beta (.v rfl) (.lam (.v rfl))

/-- An allowed context observes code through the explicitly declared primitive. -/
noncomputable def irs14FullCodeObserver :
    irs14FullCtx [] [] (.box (.arr .bool .bool)) [] [] .bool :=
  .appLeft (.appRight (irs14Has.eqc (A := .arr .bool .bool)) .hole)
    (.box irs14FullBeta_typed.1)

/-- **Quoting related functions is not a congruence of this source theory.** -/
theorem irs14FullBeta_quoted_distinct :
    ¬ irs14FullObsEq irs14FullC [] [] (.box irs14FullBetaL) (.box irs14FullBetaR)
      (.box (.arr .bool .bool)) := by
  intro h
  have hm : irs14FullMBound 0 irs14FullBetaL := by simp [irs14FullMBound, irs14FullBetaL]
  have hn : irs14FullMBound 0 irs14FullBetaR := by simp [irs14FullMBound, irs14FullBetaR]
  have hleft := (irs14FullEqCode_exact (fun _ => .leaf) (.arr .bool .bool)
    irs14FullBetaL irs14FullBetaL .leaf tt hm hm).mpr
      (by simpa only [ite_eq_left rfl, ite_true] using irs14Full_tru (fun _ => .leaf) .leaf)
  have he := (h .bool .bool irs14FullCodeObserver (fun _ => .leaf) .leaf tt).mp
    (by simpa only [irs14FullCodeObserver, irs14FullPlug] using hleft)
  have hright := (irs14FullEqCode_exact (fun _ => .leaf) (.arr .bool .bool)
    irs14FullBetaR irs14FullBetaL .leaf tt hn hm).mp
      (by simpa only [irs14FullCodeObserver, irs14FullPlug] using he)
  have hne : irs14FullBetaR ≠ irs14FullBetaL := by decide
  simp only [ite_eq_right hne] at hright
  exact (by decide : tt ≠ ff) (hright.det (irs14Full_fls _ _))

/-- A genuinely used diagonal code, followed by the outer modal parameter. -/
def irs14FullModalBody : irs14Tm := .letbox (.v 0) (.mv 1)

theorem irs14FullModalBody_typed :
    irs14Has [.nat] [.box .nat] irs14FullModalBody .nat :=
  .letbox (.v rfl) (.mv rfl)

def irs14FullSevenEnv : irs14FullModEnv := .cons (.mk (.numeral 7) .nil) .nil

theorem irs14FullModalFix_source :
    irs14FullSourceEval (.mk (.fix .nat irs14FullModalBody) irs14FullSevenEnv .nil) (.nat 7) :=
  .fix (.letbox (.var rfl .box) (.mv rfl (.numeral 7)))

/-- **Actual tree execution uses both the diagonal pair and the free modal code.** -/
theorem irs14FullModalFix_seven :
    Eval (irs14FullC (irs14FullModalTree irs14FullSevenEnv) (.fix .nat irs14FullModalBody))
      .leaf (num 7) := irs14FullSource_sound irs14FullModalFix_source

theorem irs14FullModalFix_equation (Γ : List irs14Ty) :
    irs14FullEq [.nat] Γ (.fix .nat irs14FullModalBody)
      (irs14FullModalBody.osubst (irs14FullOInst (.box (.fix .nat irs14FullModalBody)))) .nat :=
  .fix irs14FullModalBody_typed

def irs14FullArrowBody : irs14Tm := .lam .bool (.letbox (.v 1) (.v 0))

theorem irs14FullArrowBody_typed (Δ : List irs14Ty) :
    irs14Has Δ [.box (.arr .bool .bool)] irs14FullArrowBody (.arr .bool .bool) :=
  .lam (.letbox (.v rfl) (.v rfl))

theorem irs14FullArrowFix_equation (Δ Γ : List irs14Ty) :
    irs14FullEq Δ Γ (.fix (.arr .bool .bool) irs14FullArrowBody)
      (irs14FullArrowBody.osubst (irs14FullOInst (.box (.fix (.arr .bool .bool) irs14FullArrowBody))))
      (.arr .bool .bool) := .fix (irs14FullArrowBody_typed Δ)

def irs14FullProductBody : irs14Tm := .letbox (.v 0) (.pair .tru (.numeral 2))

theorem irs14FullProductFix_equation (Δ Γ : List irs14Ty) :
    irs14FullEq Δ Γ (.fix (.prod .bool .nat) irs14FullProductBody)
      (irs14FullProductBody.osubst (irs14FullOInst (.box (.fix (.prod .bool .nat) irs14FullProductBody))))
      (.prod .bool .nat) := .fix (.letbox (.v rfl) (.pair .tru (.numeral 2)))

def irs14FullQuotedClosureBody : irs14Tm := .letbox (.v 0) (.box (.lam .bool (.v 0)))

theorem irs14FullQuotedClosureFix_equation (Δ Γ : List irs14Ty) :
    irs14FullEq Δ Γ (.fix (.box (.arr .bool .bool)) irs14FullQuotedClosureBody)
      (irs14FullQuotedClosureBody.osubst
        (irs14FullOInst (.box (.fix (.box (.arr .bool .bool)) irs14FullQuotedClosureBody))))
      (.box (.arr .bool .bool)) := .fix (.letbox (.v rfl) (.box (.lam (.v rfl))))

end TreeCalculus
