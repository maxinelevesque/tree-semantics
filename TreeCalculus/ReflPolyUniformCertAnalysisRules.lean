/-
# Complete literal rule shapes for original expression analysis

**`rpu14AnPattern_value`** identifies the exact expression-analysis graph
claim. The eight **`rpu14AnalysisRules`** cover both variable tiers, leaf,
stem, fork, normal case, safe case and foreign call. Every vector operation,
normality test, earlier-table lookup and polynomial side operation appears
as an authenticated child claim, including both heads bound by safe case.

Not proved here. This module declares finite schemas; their conditional
typed graph soundness and canonical generation from every successful rptAn
computation, the peak/compiler/root clusters and all-source admission remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertVectorInspect
import TreeCalculus.ReflPolyUniformCertLookup

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PC (n : Nat) : Rpu14Pattern := .fork .leaf (rpu14PatternNum n)
def rpu14PX : Rpu14Pattern := .stem .leaf
def rpu14PAdd (a b : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 1) (.fork a b)
def rpu14PMul (a b : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 2) (.fork a b)
def rpu14PComp (a b : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 3) (.fork a b)
def rpu14PAn (st sz cs : Rpu14Pattern) : Rpu14Pattern := rpu14PatternFrame [st,sz,cs]
def rpu14PFOStem (e : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 2) e
def rpu14PFOFork (a b : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 3) (.fork a b)
def rpu14PFOCase (e a b c : Rpu14Pattern) : Rpu14Pattern :=
  .fork (rpu14PatternNum 4) (.fork e (.fork a (.fork b c)))
def rpu14PFOCall (f e : Rpu14Pattern) : Rpu14Pattern := .fork (rpu14PatternNum 5) (.fork f e)

def rpu14AnPattern (sigs Γ e st sz cs : Rpu14Pattern) : Rpu14Pattern :=
  rpu14ClaimPattern 50 [sigs,Γ,e] (rpu14PAn st sz cs)

theorem rpu14AnPattern_value (sigs Γ e st sz cs : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14AnPattern sigs Γ e st sz cs).value ρ=rpu14Claim 50
      [sigs.value ρ,Γ.value ρ,e.value ρ] (rpu14FrameList [st.value ρ,sz.value ρ,cs.value ρ]) := by
  simp only [rpu14AnPattern,rpu14ClaimPattern_value,rpu14PAn,rpu14PatternFrame_value,
    List.map_cons,List.map_nil]

def rpu14AnVarNormalRule : Rpu14Schema :=
  ⟨3,rpu14AnPattern (.var 0) (.var 1) (.fork .leaf (.var 2)) (rpu14PC 1) rpu14PX .leaf,
    [rpu14ClaimPattern 18 [.var 1,.var 2] .leaf]⟩
def rpu14AnVarSafeRule : Rpu14Schema :=
  ⟨4,rpu14AnPattern (.var 0) (.var 1) (.fork .leaf (.var 2)) (rpu14PC 1) (rpu14PC 0) (.var 3),
    [rpu14ClaimPattern 18 [.var 1,.var 2] (.stem .leaf),rpu14ClaimPattern 22 [.var 2] (.var 3)]⟩
def rpu14AnLeafRule : Rpu14Schema :=
  ⟨2,rpu14AnPattern (.var 0) (.var 1) (.fork (.stem .leaf) .leaf) (rpu14PC 1) (rpu14PC 1) .leaf,[]⟩
def rpu14AnStemRule : Rpu14Schema :=
  ⟨6,rpu14AnPattern (.var 0) (.var 1) (rpu14PFOStem (.var 2))
    (rpu14PAdd (.var 3) (rpu14PC 1)) (rpu14PAdd (.var 4) (rpu14PC 1)) (.var 5),
    [rpu14AnPattern (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)]⟩
def rpu14AnForkRule : Rpu14Schema :=
  ⟨11,rpu14AnPattern (.var 0) (.var 1) (rpu14PFOFork (.var 2) (.var 3))
    (rpu14PAdd (rpu14PAdd (.var 4) (.var 7)) (rpu14PC 1))
    (rpu14PAdd (rpu14PAdd (.var 5) (.var 8)) (rpu14PC 1)) (.var 10),
    [rpu14AnPattern (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6),
     rpu14AnPattern (.var 0) (.var 1) (.var 3) (.var 7) (.var 8) (.var 9),
     rpu14ClaimPattern 10 [.var 6,.var 9] (.var 10)]⟩

def rpu14AnCaseNormalRule : Rpu14Schema :=
  ⟨24,rpu14AnPattern (.var 0) (.var 1) (rpu14PFOCase (.var 2) (.var 3) (.var 4) (.var 5))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 6) (rpu14PC 1)) (.var 9))
      (rpu14PComp (.var 12) (.var 20))) (rpu14PComp (.var 15) (.var 20)))
    (rpu14PAdd (rpu14PAdd (.var 10) (rpu14PComp (.var 13) (.var 20)))
      (rpu14PComp (.var 16) (.var 20))) (.var 22),
    [rpu14AnPattern (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8),
     rpu14AnPattern (.var 0) (.var 1) (.var 3) (.var 9) (.var 10) (.var 11),
     rpu14AnPattern (.var 0) (rpu14VectorConsPattern .leaf (.var 1)) (.var 4) (.var 12) (.var 13) (.var 14),
     rpu14AnPattern (.var 0) (rpu14VectorConsPattern .leaf (rpu14VectorConsPattern .leaf (.var 1)))
       (.var 5) (.var 15) (.var 16) (.var 17),
     rpu14ClaimPattern 20 [.var 8] (.stem .leaf),
     rpu14ClaimPattern 21 [.var 14] (.var 18),
     rpu14ClaimPattern 21 [.var 17] (.var 23),rpu14ClaimPattern 21 [.var 23] (.var 19),
     rpu14ClaimPattern 25 [.var 7] (.var 20),
     rpu14ClaimPattern 11 [.var 18,.var 19] (.var 21),
     rpu14ClaimPattern 11 [.var 11,.var 21] (.var 22)]⟩

def rpu14AnCaseSafeRule : Rpu14Schema :=
  ⟨31,rpu14AnPattern (.var 0) (.var 1) (rpu14PFOCase (.var 2) (.var 3) (.var 4) (.var 5))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 6) (rpu14PC 1)) (.var 9)) (.var 12)) (.var 15))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 10) (.var 13)) (.var 16)) (.var 26)) (.var 30),
    [rpu14AnPattern (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8),
     rpu14AnPattern (.var 0) (.var 1) (.var 3) (.var 9) (.var 10) (.var 11),
     rpu14AnPattern (.var 0) (rpu14VectorConsPattern (.stem .leaf) (.var 1))
       (.var 4) (.var 12) (.var 13) (.var 14),
     rpu14AnPattern (.var 0) (rpu14VectorConsPattern (.stem .leaf)
       (rpu14VectorConsPattern (.stem .leaf) (.var 1))) (.var 5) (.var 15) (.var 16) (.var 17),
     rpu14ClaimPattern 20 [.var 8] .leaf,
     rpu14ClaimPattern 24 [.var 14] (rpu14PatternFrame [.var 18,.var 19]),
     rpu14ClaimPattern 24 [.var 17] (rpu14PatternFrame [.var 20,.var 21]),
     rpu14ClaimPattern 24 [.var 21] (rpu14PatternFrame [.var 22,.var 23]),
     rpu14ClaimPattern 3 [.var 20,.var 22] (.var 24),
     rpu14ClaimPattern 3 [.var 18,.var 24] (.var 25),
     rpu14ClaimPattern 26 [.var 25,.var 7] (.var 26),
     rpu14ClaimPattern 11 [.var 19,.var 23] (.var 27),
     rpu14ClaimPattern 11 [.var 11,.var 27] (.var 28),
     rpu14ClaimPattern 12 [.var 25,.var 8] (.var 29),
     rpu14ClaimPattern 10 [.var 28,.var 29] (.var 30)]⟩

def rpu14AnCallRule : Rpu14Schema :=
  ⟨16,rpu14AnPattern (.var 0) (.var 1) (rpu14PFOCall (.var 2) (rpu14PFOFork (.var 3) (.var 4)))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd (.var 8) (.var 11)) (rpu14PC 2))
      (rpu14PComp (.var 5) (.var 9)))
    (rpu14PAdd (rpu14PComp (.var 6) (.var 9)) (.var 14)) (.var 15),
    [rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PatternFrame [.var 5,.var 6,.var 7]),
     rpu14AnPattern (.var 0) (.var 1) (.var 3) (.var 8) (.var 9) (.var 10),
     rpu14AnPattern (.var 0) (.var 1) (.var 4) (.var 11) (.var 12) (.var 13),
     rpu14ClaimPattern 20 [.var 10] (.stem .leaf),
     rpu14ClaimPattern 26 [.var 7,.var 12] (.var 14),
     rpu14ClaimPattern 12 [.var 7,.var 13] (.var 15)]⟩

def rpu14AnalysisRules : List Rpu14Schema :=
  [rpu14AnVarNormalRule,rpu14AnVarSafeRule,rpu14AnLeafRule,rpu14AnStemRule,rpu14AnForkRule,
   rpu14AnCaseNormalRule,rpu14AnCaseSafeRule,rpu14AnCallRule]

end Tree
end TreeCalculus
