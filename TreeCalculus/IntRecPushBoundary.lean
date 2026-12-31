/-
# A precise obstruction to quotienting inspected source syntax

UNCOMPILED draft. Equal permitted ground behavior does not give literal
source-code equality. The two compiled source inspectors below return
different Booleans for a ground source equation. Thus a categorical model
cannot obtain literal AST quotation merely by quotienting this behavioral
equation. This refutes that particular construction, not the existence of a
P-category/exposure model with the appropriate distinct equality layers.
-/
import TreeCalculus.IntRecPushCosts

namespace TreeCalculus
open Tree

def irpBoundaryLeft : irs14Tm := .app .succ (.numeral 1)
def irpBoundaryRight : irs14Tm := .numeral 2

theorem irpBoundary_equation :
    irs14FullEq [] [] irpBoundaryLeft irpBoundaryRight .nat := .natSucc 1

theorem irpBoundary_observation :
    irs14FullObsEq irs14FullC [] [] irpBoundaryLeft irpBoundaryRight .nat :=
  irs14FullEq_sound irpBoundary_equation

theorem irpBoundary_ast_distinct :
    irs14TmCode irpBoundaryLeft ≠ irs14TmCode irpBoundaryRight := by decide

def irpLiteralQuoteRespects : Prop :=
  ∀ M N A, irs14FullEq [] [] M N A → irs14TmCode M = irs14TmCode N

theorem irpLiteralQuote_quotient_obstruction : ¬ irpLiteralQuoteRespects := by
  intro h
  exact irpBoundary_ast_distinct (h _ _ _ irpBoundary_equation)

def irpBoundaryInspect (M : irs14Tm) : irs14Tm :=
  .app (.app (.eqc .nat) (.box M)) (.box irpBoundaryRight)

theorem irpBoundaryInspect_typed (M : irs14Tm) (hM : irs14Has [] [] M .nat) :
    irs14Has [] [] (irpBoundaryInspect M) .bool :=
  .app (.app .eqc (.box hM)) (.box (.numeral 2))

theorem irpBoundaryInspect_left_source :
    irs14FullSourceEval (.mk (irpBoundaryInspect irpBoundaryLeft) .nil .nil) .fls :=
  .eqFalse (.eqFirst .eqc) .box .box (by decide)

theorem irpBoundaryInspect_right_source :
    irs14FullSourceEval (.mk (irpBoundaryInspect irpBoundaryRight) .nil .nil) .tru :=
  .eqTrue (.eqFirst .eqc) .box .box rfl

theorem irpBoundaryInspect_left_run :
    Eval (irs14FullC (irs14FullModalTree .nil) (irpBoundaryInspect irpBoundaryLeft)) .leaf ff :=
  irs14FullSource_sound irpBoundaryInspect_left_source

theorem irpBoundaryInspect_right_run :
    Eval (irs14FullC (irs14FullModalTree .nil) (irpBoundaryInspect irpBoundaryRight)) .leaf tt :=
  irs14FullSource_sound irpBoundaryInspect_right_source

end TreeCalculus
