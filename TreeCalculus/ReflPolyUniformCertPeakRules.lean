/-
# Complete finite expression-peak computation rule shapes

**`rpu14PeakAnPattern_value`** identifies the exact intermediate-analysis
graph claim. The eight **`rpu14PeakAnalysisRules`** cover every original
expression branch, both case tiers and foreign calls. Each coefficient sum,
product, zero test, normal-bound substitution and actual peak-table lookup
is an authenticated smaller child claim.

Not proved here. These are finite schema declarations. Their typed graph
soundness, canonical generation, whole-table/compiler/resource root assembly
and full all-source admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisRules

namespace TreeCalculus
namespace Tree

def rpu14PPeak (normal safe : Rpu14Pattern) : Rpu14Pattern := rpu14PatternFrame [normal,safe]
def rpu14PeakAnPattern (sigs peaks Γ e normal safe : Rpu14Pattern) : Rpu14Pattern :=
  rpu14ClaimPattern 60 [sigs,peaks,Γ,e] (rpu14PPeak normal safe)

theorem rpu14PeakAnPattern_value (sigs peaks Γ e normal safe : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PeakAnPattern sigs peaks Γ e normal safe).value ρ=rpu14Claim 60
      [sigs.value ρ,peaks.value ρ,Γ.value ρ,e.value ρ] (rpu14FrameList [normal.value ρ,safe.value ρ]) := by
  simp only [rpu14PeakAnPattern,rpu14PPeak,rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil]

def rpu14PeakVarRule (kind : Rpu14Pattern) : Rpu14Schema :=
  ⟨4,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.fork .leaf (.var 3))
    (rpu14PC 0) (rpu14PatternNum 1),[rpu14ClaimPattern 18 [.var 2,.var 3] kind]⟩
def rpu14PeakLeafRule : Rpu14Schema :=
  ⟨3,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.fork (.stem .leaf) .leaf)
    (rpu14PC 0) (rpu14PatternNum 1),[]⟩
def rpu14PeakStemRule : Rpu14Schema :=
  ⟨6,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (rpu14PFOStem (.var 3))
    (rpu14PAdd (.var 4) (rpu14PC 1)) (.var 5),
    [rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]⟩
def rpu14PeakForkRule : Rpu14Schema :=
  ⟨10,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (rpu14PFOFork (.var 3) (.var 4))
    (rpu14PAdd (rpu14PAdd (.var 5) (.var 7)) (rpu14PC 1)) (.var 9),
    [rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 4) (.var 7) (.var 8),
     rpu14ClaimPattern 0 [.var 6,.var 8] (.var 9)]⟩

def rpu14PeakCaseNormalRule : Rpu14Schema :=
  ⟨24,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2)
    (rpu14PFOCase (.var 3) (.var 4) (.var 5) (.var 6))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 10) (.var 12))
      (rpu14PComp (.var 14) (.var 18))) (rpu14PComp (.var 16) (.var 18))) (.var 20)) (.var 23),
    [rpu14AnPattern (.var 0) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 3) (.var 10) (.var 11),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13),
     rpu14PeakAnPattern (.var 0) (.var 1) (rpu14VectorConsPattern .leaf (.var 2)) (.var 5) (.var 14) (.var 15),
     rpu14PeakAnPattern (.var 0) (.var 1) (rpu14VectorConsPattern .leaf (rpu14VectorConsPattern .leaf (.var 2)))
       (.var 6) (.var 16) (.var 17),
     rpu14ClaimPattern 20 [.var 9] (.stem .leaf),rpu14ClaimPattern 25 [.var 8] (.var 18),
     rpu14ClaimPattern 0 [.var 15,.var 17] (.var 19),
     rpu14ClaimPattern 26 [.var 19,rpu14PAdd (.var 8) (rpu14PC 1)] (.var 20),
     rpu14ClaimPattern 0 [.var 11,.var 13] (.var 21),
     rpu14ClaimPattern 0 [.var 21,.var 15] (.var 22),
     rpu14ClaimPattern 0 [.var 22,.var 17] (.var 23)]⟩

def rpu14PeakCaseSafeRule : Rpu14Schema :=
  ⟨24,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2)
    (rpu14PFOCase (.var 3) (.var 4) (.var 5) (.var 6))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 10) (.var 12)) (.var 14)) (.var 16))
      (.var 19)) (.var 23),
    [rpu14AnPattern (.var 0) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 3) (.var 10) (.var 11),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13),
     rpu14PeakAnPattern (.var 0) (.var 1) (rpu14VectorConsPattern (.stem .leaf) (.var 2))
       (.var 5) (.var 14) (.var 15),
     rpu14PeakAnPattern (.var 0) (.var 1) (rpu14VectorConsPattern (.stem .leaf)
       (rpu14VectorConsPattern (.stem .leaf) (.var 2))) (.var 6) (.var 16) (.var 17),
     rpu14ClaimPattern 20 [.var 9] .leaf,
     rpu14ClaimPattern 0 [.var 15,.var 17] (.var 18),
     rpu14ClaimPattern 26 [.var 18,rpu14PAdd (.var 10) (rpu14PC 2)] (.var 19),
     rpu14ClaimPattern 0 [.var 11,.var 13] (.var 20),
     rpu14ClaimPattern 0 [.var 11,rpu14PatternNum 1] (.var 21),
     rpu14ClaimPattern 1 [.var 18,.var 21] (.var 22),
     rpu14ClaimPattern 0 [.var 20,.var 22] (.var 23)]⟩

def rpu14PeakCallRule : Rpu14Schema :=
  ⟨23,rpu14PeakAnPattern (.var 0) (.var 1) (.var 2)
    (rpu14PFOCall (.var 3) (rpu14PFOFork (.var 4) (.var 5)))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 12) (.var 14))
      (rpu14PComp (.var 16) (.var 7))) (.var 18)) (rpu14PC 1)) (.var 22),
    [rpu14AnPattern (.var 0) (.var 2) (.var 4) (.var 6) (.var 7) (.var 8),
     rpu14AnPattern (.var 0) (.var 2) (.var 5) (.var 9) (.var 10) (.var 11),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13),
     rpu14PeakAnPattern (.var 0) (.var 1) (.var 2) (.var 5) (.var 14) (.var 15),
     rpu14ClaimPattern 18 [.var 1,.var 3] (rpu14PPeak (.var 16) (.var 17)),
     rpu14ClaimPattern 20 [.var 8] (.stem .leaf),
     rpu14ClaimPattern 26 [.var 17,.var 10] (.var 18),
     rpu14ClaimPattern 23 [.var 11] (.var 19),
     rpu14ClaimPattern 1 [.var 17,.var 19] (.var 20),
     rpu14ClaimPattern 0 [.var 13,.var 15] (.var 21),
     rpu14ClaimPattern 0 [.var 21,.var 20] (.var 22)]⟩

def rpu14PeakAnalysisRules : List Rpu14Schema :=
  [rpu14PeakVarRule .leaf,rpu14PeakVarRule (.stem .leaf),rpu14PeakLeafRule,rpu14PeakStemRule,
   rpu14PeakForkRule,rpu14PeakCaseNormalRule,rpu14PeakCaseSafeRule,rpu14PeakCallRule]

end Tree
end TreeCalculus
