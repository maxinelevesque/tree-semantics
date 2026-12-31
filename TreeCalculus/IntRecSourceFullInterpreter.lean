/-
# An actual closed-tree interpreter for represented paired source code

**`irs14FullInterpreter_first`** supplies the quoted source code pair to
an actual curried tree program. **`irs14FullInterpreter_eval`** proves its
second call executes exactly the compilation of that pair's represented
closed source term. **`irs14FullInterpreter_typed`** combines this literal
execution fact with closed source typing and injective AST metadata.
The representation contains a verified executable component as well as its
source AST; the interpreter reads that component, whose same-source invariant
is proved rather than assumed.

Not proved here. This is an interpreter of valid paired representations,
not a decoder for arbitrary unpaired AST trees or a categorical exposure law.
-/
import TreeCalculus.IntRecSourceFullClosureTyping

namespace TreeCalculus

open Tree
open Expr

/-- Execute the executable component of a paired source representation. -/
def irs14FullRunCodeBody : Expr (Option (Option Empty)) :=
  .app (.app (.const sndT) (.var (some none))) (.var none)

def irs14FullInterpreter : Tree := lam ρ0 (abs irs14FullRunCodeBody)

/-- Supplying a quotation retains it for the eventual ordinary environment. -/
theorem irs14FullInterpreter_first (q : Tree) :
    Eval irs14FullInterpreter q (lam (ext ρ0 q) irs14FullRunCodeBody) :=
  lam_spec (lam_ev _ _)

/-- **Interpreting paired code executes precisely its represented closed source.** -/
theorem irs14FullInterpreter_eval (c : irs14FullCode) (γ r : Tree) :
    Eval (lam (ext ρ0 (irs14FullCodeTree c)) irs14FullRunCodeBody) γ r ↔
      Eval (irs14FullC (irs14FullModalTree .nil) (irs14FullCodeSource c)) γ r := by
  rw [← irs14FullCodeExec_closed c]
  constructor
  · intro h
    have he := lam_spec_conv h
    cases he with
    | app hf hγ hr =>
      cases hf with
      | app hs hq hproj =>
        cases hs; cases hq; cases hγ
        cases hproj.det (sndT_eval _ _)
        exact hr
  · intro h
    exact lam_spec (Ev.app
      (Ev.app (.const sndT) (.var (some none)) (sndT_eval _ _)) (.var none) h)

/-- A typed quotation has one closed typed source and the verified interpreter behavior. -/
theorem irs14FullInterpreter_typed {c : irs14FullCode} {A : irs14Ty}
    (hc : irs14FullCodeHas c A) :
    ∃ M, irs14Has [] [] M A ∧ irs14FullCodeAst c = irs14TmCode M ∧
      ∀ γ r, Eval (lam (ext ρ0 (irs14FullCodeTree c)) irs14FullRunCodeBody) γ r ↔
        Eval (irs14FullC (irs14FullModalTree .nil) M) γ r :=
  ⟨_, irs14FullCodeSource_typed hc, rfl, irs14FullInterpreter_eval c⟩

end TreeCalculus
