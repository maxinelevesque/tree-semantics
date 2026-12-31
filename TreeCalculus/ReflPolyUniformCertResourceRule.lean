/-
# One fixed all-source resource-root schema

**`rpu14ResourceGrade_formula`** and **`rpu14ResourceCoefficient_formula`**
identify the exact original time/output/peak grade and all charged source
constants. **`rpu14ResourceRootRule`** authenticates the original whole-table
checker, independent peak checker, selected signatures, literal compiled
entry and compiler sizes before comparing the derived grade and allowance.
Its syntax is independent of the interpreted degree and program.

Not proved here. Root soundness, canonical all-source admission and the
fresh accepted diagonal are separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertNumberRules
import TreeCalculus.ReflPolyUniformCertVerticalRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

open Rpu14Number in
def rpu14ResourceGradeExpr : Rpu14Number := .max (.c 1) (.max (.v 0) (.max (.v 2) (.v 5)))

open Rpu14Number in
def rpu14ResourceCoefficientExpr : Rpu14Number :=
  .add (.add (.add (.add
    (.add (.mul (.add (.add (.c 604) (.mul (.c 14) (.v 11))) (.v 10)) (.v 1)) (.c 18))
    (.add (.v 3) (.v 4)))
    (.mul (.c 2) (.add (.add (.add (.v 8) (.v 6)) (.v 7)) (.c 1))))
    (.mul (.c 2) (.v 9)))
    (.mul (.c 2) (.add (.v 10) (.c 1)))

def rpu14ResourceNumbers (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) : List Nat :=
  [σ.st.deg,σ.st.coef,σ.sz.deg,σ.sz.coef,σ.c,p.normal.deg,p.normal.coef,p.safe,
   (fxCompile P).size,(rpu14CompilerOmega P).size,P.length,rptVmax P]

theorem rpu14ResourceGrade_formula (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) :
    rpu14ResourceGradeExpr.ev (rpu14ResourceNumbers P σ p)=rpu14SourceGrade σ p := by rfl

theorem rpu14ResourceCoefficient_formula (P : List FO) (σ : RptSig) (p : Rpu14PeakSig) :
    rpu14ResourceCoefficientExpr.ev (rpu14ResourceNumbers P σ p)=rpu14SourceCoefficient P σ p := by rfl

theorem rpu14Resource_from_bounds {P : List FO} {σ : RptSig} {p : Rpu14PeakSig} {d C : Nat}
    (hd : rpu14SourceGrade σ p≤d) (hC : rpu14SourceCoefficient P σ p≤C) :
    rpu14SourceResource d C P σ p := by
  rcases rpu14SourceResource_canonical P σ p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  exact ⟨Nat.le_trans h1 hd,Nat.le_trans h2 hd,Nat.le_trans h3 hd,Nat.le_trans h4 hd,
    Nat.le_trans h5 hC,Nat.le_trans h6 hC,Nat.le_trans h7 hC,Nat.le_trans h8 hC,Nat.le_trans h9 hC⟩

def rpu14RootEnvPattern : Rpu14Pattern :=
  rpu14PatternFrame [.var 15,.var 16,.var 17,.var 18,.var 9,.var 19,.var 20,.var 11,
    .var 21,.var 22,.var 23,.var 24]

def rpu14ResourceRootRule : Rpu14Schema :=
  ⟨27,rpu14ClaimPattern 35 [.var 0,.var 1,.var 2,.var 3,.var 4] (.stem .leaf),
    [rpu14WellPattern 44 (.var 0),
     rpu14WellPattern 40 (.var 1),rpu14WellPattern 40 (.var 2),rpu14WellPattern 40 (.var 3),
     rpu14ClaimPattern 53 [.var 0] (.var 5),rpu14ClaimPattern 63 [.var 0] (.var 6),
     rpu14ClaimPattern 18 [.var 5,.var 1] (rpu14PatternFrame [.var 7,.var 8,.var 9]),
     rpu14ClaimPattern 18 [.var 6,.var 1] (rpu14PatternFrame [.var 10,.var 11]),
     rpu14ClaimPattern 78 [.var 0,.var 1] (.var 4),
     rpu14ClaimPattern 76 [.var 0] (.var 12),rpu14ClaimPattern 77 [.var 12] (.var 13),
     rpu14ClaimPattern 79 [.var 12] (.var 14),
     rpu14ClaimPattern 81 [.var 7] (rpu14PStatsPair (.var 15) (.var 16)),
     rpu14ClaimPattern 81 [.var 8] (rpu14PStatsPair (.var 17) (.var 18)),
     rpu14ClaimPattern 81 [.var 10] (rpu14PStatsPair (.var 19) (.var 20)),
     rpu14ClaimPattern 80 [.var 13] (.var 21),rpu14ClaimPattern 80 [.var 14] (.var 22),
     rpu14ClaimPattern 83 [.var 12] (rpu14PStatsPair (.var 23) (.var 24)),
     rpu14ClaimPattern 84 [rpu14RootEnvPattern,rpu14PatternLiteral rpu14ResourceGradeExpr.code] (.var 25),
     rpu14ClaimPattern 84 [rpu14RootEnvPattern,rpu14PatternLiteral rpu14ResourceCoefficientExpr.code] (.var 26),
     rpu14ClaimPattern 4 [.var 25,.var 2] (.stem .leaf),rpu14ClaimPattern 4 [.var 26,.var 3] (.stem .leaf)]⟩

end Tree
end TreeCalculus
