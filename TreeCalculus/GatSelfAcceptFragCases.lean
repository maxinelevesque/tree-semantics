/-
# Finite numeric constructor equations for the original restricted grammar

The parser is reduced on symbolic field codes before concrete certificates
are substituted. This keeps primitive pairing arithmetic separate from the
recursive equation proof and preserves the exact original encoding.

* **`gsa14FragStepProblem`**: recognized endpoints reduce the exact original
  problem parser to its finite rule dispatch.
* **`gsa14FragRuleRefl`**, **`gsa14FragRuleSymm`**,
  **`gsa14FragRuleTrans`**, **`gsa14FragRuleMul`**,
  **`gsa14FragRuleAx`**: finite original-tag computation equations.

Not proved here. Uniform internal numeric certificate soundness or arbitrary
numeric grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragSyntax

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

local notation "A" => gskAlgOf gskNice

theorem gsa14FragProblem_code (a b : Tm) (d : Deriv) :
    gskProb (.tmEq gsa14MonCtx2 a b Examples.Mon.M) d =
      gsa14FragProblem A (ginCodeTm a) (ginCodeTm b) (gskCodeD d) := rfl

theorem gsa14FragStepProblem (termOK r : Nat → Bool) (a b k d : Nat)
    (ha : termOK a = true) (hb : termOK b = true) :
    gsa14FragStepA A termOK r (gsa14FragProblem A a b (ginPair k d)) =
      gsa14FragRule A termOK r a b k d := by
  simp only [gsa14FragStepA, gsa14FragProblem, gskJTmEq, gskF2, gskF3, gskT2, gskT3,
    gskAlgOf, gskNice_pair, gskNice_l, gskNice_r, gskNice_eq, decide_true, gsa14FragAnds,
    gskAnd, ha, hb, Bool.cond_true]
  have hCond (b : Bool) : cond b true false = b := by cases b <;> rfl
  exact hCond _

theorem gsa14FragRuleRefl (termOK r : Nat → Bool) (a b d : Nat) :
    gsa14FragRule A termOK r a b (6 : Nat) d = decide (a = b) := by
  simp [gsa14FragRule, gskAlgOf]

theorem gsa14FragRuleSymm (termOK r : Nat → Bool) (a b d : Nat) :
    gsa14FragRule A termOK r a b (7 : Nat) d = r (gsa14FragProblem A b a d) := by
  simp [gsa14FragRule, gskAlgOf]

theorem gsa14FragRuleTrans (termOK r : Nat → Bool) (a b c d1 d2 : Nat) :
    gsa14FragRule A termOK r a b (8 : Nat) (ginPair c (ginPair d1 d2)) =
      gsa14FragAnds A [r (gsa14FragProblem A a c d1), r (gsa14FragProblem A c b d2)] := by
  simp [gsa14FragRule, gskAlgOf, gskF2, gskT2]

theorem gsa14FragRuleMul (termOK r : Nat → Bool) (a b d : Nat) :
    gsa14FragRule A termOK r a b (10 : Nat) d = gsa14FragMul A r a b d := by
  simp [gsa14FragRule, gskAlgOf]

theorem gsa14FragRuleAx (termOK r : Nat → Bool) (a b d : Nat) :
    gsa14FragRule A termOK r a b (11 : Nat) d = gsa14FragAx A termOK a b d := by
  simp [gsa14FragRule, gskAlgOf]

/-- The literal syntax-code unit view performs only finite primitive work. -/
theorem gsa14FragUnit_code : gsa14FragUnit A (ginCodeTm Examples.Mon.e) = true := by
  simp [gsa14FragUnit, gsa14FragArgs, gsa14FragAnds, gskAnd, Examples.Mon.e,
    gskCodeTm_op, gskCodeL_nil, gskAlgOf, gskNice_odd, gskNice_half,
    gskHalf_op]

theorem gsa14FragBinary_mul (a b : Tm) :
    gsa14FragBinary A (ginCodeTm (Examples.Mon.mul a b)) = true := by
  simp [gsa14FragBinary, gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand,
    Examples.Mon.mul, gskCodeTm_op, gskCodeL_cons, gskCodeL_nil, gskAlgOf,
    gskNice_odd, gskNice_half, gskHalf_op]

theorem gsa14FragLeft_mul (a b : Tm) :
    gsa14FragLeft A (ginCodeTm (Examples.Mon.mul a b)) = ginCodeTm a := by
  simp [gsa14FragLeft, gsa14FragArgs, Examples.Mon.mul, gskCodeTm_op,
    gskCodeL_cons, gskCodeL_nil, gskAlgOf, gskNice_half, gskHalf_op]

theorem gsa14FragRight_mul (a b : Tm) :
    gsa14FragRight A (ginCodeTm (Examples.Mon.mul a b)) = ginCodeTm b := by
  simp [gsa14FragRight, gsa14FragArgs, Examples.Mon.mul, gskCodeTm_op,
    gskCodeL_cons, gskCodeL_nil, gskAlgOf, gskNice_half, gskHalf_op]

theorem gsa14FragMul_code (r : Nat → Bool) (a a' b b' : Tm) (d1 d2 dc : Nat) :
    gsa14FragMul A r (ginCodeTm (Examples.Mon.mul a b)) (ginCodeTm (Examples.Mon.mul a' b'))
      (ginPair 20 (ginPair d1 (ginPair 20 (ginPair d2 (ginPair 19 dc))))) =
      gsa14FragAnds A [r (gsa14FragProblem A (ginCodeTm a) (ginCodeTm a') d1),
        r (gsa14FragProblem A (ginCodeTm b) (ginCodeTm b') d2)] := by
  simp only [gsa14FragMul, gsa14FragBinary_mul, gsa14FragLeft_mul, gsa14FragRight_mul]
  simp only [gskAlgOf, gskNice_r, gskNice_l, gskNice_eq, decide_true,
    gsa14FragAnds, gskAnd, Bool.cond_true]

theorem gsa14FragAx_unitL (termOK : Nat → Bool) (a : Tm) (dc : Nat) :
    gsa14FragAx A termOK (ginCodeTm (Examples.Mon.mul Examples.Mon.e a)) (ginCodeTm a)
      (ginPair 3 (ginPair (ginCodeL [a]) dc)) = true := by
  simp only [gsa14FragAx, gsa14FragUnitL, gsa14FragBinary_mul,
    gsa14FragLeft_mul, gsa14FragRight_mul, gsa14FragUnit_code]
  simp [gskF2, gsa14FragAnds, gskAnd, gskNand, gskAlgOf, gskCodeL_cons, gskCodeL_nil]

theorem gsa14FragAx_unitR (termOK : Nat → Bool) (a : Tm) (dc : Nat) :
    gsa14FragAx A termOK (ginCodeTm (Examples.Mon.mul a Examples.Mon.e)) (ginCodeTm a)
      (ginPair 4 (ginPair (ginCodeL [a]) dc)) = true := by
  simp only [gsa14FragAx, gsa14FragUnitR, gsa14FragBinary_mul,
    gsa14FragLeft_mul, gsa14FragRight_mul, gsa14FragUnit_code]
  simp [gskF2, gsa14FragAnds, gskAnd, gskNand, gskAlgOf, gskCodeL_cons, gskCodeL_nil]

theorem gsa14FragAx_assoc (termOK : Nat → Bool) (a b c : Tm) (dc : Nat)
    (ha : termOK (ginCodeTm (Examples.Mon.mul a b)) = true)
    (hb : termOK (ginCodeTm (Examples.Mon.mul b c)) = true) :
    gsa14FragAx A termOK (ginCodeTm (Examples.Mon.mul (Examples.Mon.mul a b) c))
      (ginCodeTm (Examples.Mon.mul a (Examples.Mon.mul b c)))
      (ginPair 5 (ginPair (ginCodeL [a, b, c]) dc)) = true := by
  simp only [gsa14FragAx, gsa14FragAssoc, gsa14FragBinary_mul,
    gsa14FragLeft_mul, gsa14FragRight_mul, ha, hb]
  simp [gskF2, gsa14FragAnds, gskAnd, gskNand, gskAlgOf, gskCodeL_cons, gskCodeL_nil]

end Gat
end TreeCalculus
