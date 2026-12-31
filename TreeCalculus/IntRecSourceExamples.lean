/-
# Source unfolding with an actually used diagonal variable

**`irs14FixUsesCode_source`** unfolds a Boolean body that reads its own
quotation through let-box. **`irs14FixUsesCodeArrow_source`** does the same
under an ordinary lambda, with the diagonal variable at index one.
**`irs14FixUsesCodeArrow_false`** executes that recursive function on false
and returns false. These supplement the constant-body source-fix examples.

Not proved here. The examples use the existing CBV compiler and do not
supply the remaining CBN equation or adequacy theorem.
-/
import TreeCalculus.IntRecSourceFix

namespace TreeCalculus

open Tree

/-- Reads its own quotation but does not recursively force its contents. -/
def irs14UsesCodeBody : IrcTm := .letbox (.v 0) .tru

/-- The diagonal variable is used, rather than omitted from the body. -/
theorem irs14FixUsesCode_source {Δ Γ : List IrcTy} :
    irbBoth Δ Γ (.fix .bool irs14UsesCodeBody)
      (.letbox (.box (.fix .bool irs14UsesCodeBody)) .tru) .bool := by
  simpa only [irs14UsesCodeBody, IrcTm.osubst, ircOInst] using
    (irs14FixSource (Δ := Δ) (Γ := Γ) (IrcHas.letbox (IrcHas.v rfl) IrcHas.tru))

/-- A source identity function that reads its diagonal quotation under lambda. -/
def irs14UsesCodeArrowBody : IrcTm := .lam .bool (.letbox (.v 1) (.v 0))

def irs14UsesCodeArrow : IrcTm := .fix (.arr .bool .bool) irs14UsesCodeArrowBody

theorem irs14UsesCodeArrowBody_typed {Δ : List IrcTy} :
    IrcHas Δ [.box (.arr .bool .bool)] irs14UsesCodeArrowBody (.arr .bool .bool) :=
  .lam (.letbox (.v rfl) (.v rfl))

/-- Actual source substitution shifts past lambda and the modal let binder. -/
theorem irs14FixUsesCodeArrow_source {Δ Γ : List IrcTy} :
    irbBoth Δ Γ irs14UsesCodeArrow
      (.lam .bool (.letbox (.box irs14UsesCodeArrow) (.v 0))) (.arr .bool .bool) := by
  simpa only [irs14UsesCodeArrow, irs14UsesCodeArrowBody, IrcTm.osubst,
    ircOUp, ircOInst, IrcTm.oren, IrcTm.mren] using
    (irs14FixSource (Γ := Γ) (irs14UsesCodeArrowBody_typed (Δ := Δ)))

/-- The quotation-using recursive source function actually returns its argument. -/
theorem irs14FixUsesCodeArrow_false (δ : Nat → Tree) (γ : Tree) :
    Eval (ircC δ (.app irs14UsesCodeArrow .fls)) γ ff := by
  apply ircApp_eval
    (ircFix_unfold.mpr (ircLam_eval δ .bool (.letbox (.v 1) (.v 0)) _))
    (ircFls_eval δ γ)
  apply ircClo_apply
  apply ircLetbox_eval
  · rw [ircC_v]
    exact ircProj_eval_succ (ircProj_eval_zero .leaf (ircC δ irs14UsesCodeArrow))
  · rw [ircC_v]
    exact ircProj_eval_zero _ ff

end TreeCalculus
