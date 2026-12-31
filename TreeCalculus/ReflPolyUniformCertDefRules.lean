/-
# Literal original definition-signature certificate rules

**`rpu14DefPattern_value`** identifies the exact definition-signature
claim. **`rpu14DefinitionRules`** declares both original plain and fold
branches: the plain branch authenticates all three coefficient heads and
both sums; the fold branch authenticates all three actual foreign signatures
and each coefficient-at-most-one comparison.

Not proved here. These finite schemas still require graph soundness and
canonical generation, followed by whole-table, peak/compiler/resource
certificates and all-source admission.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisRules

namespace TreeCalculus
namespace Tree

def rpu14PSig (st sz c : Rpu14Pattern) : Rpu14Pattern := rpu14PatternFrame [st,sz,c]
def rpu14DefPattern (sigs defn st sz c : Rpu14Pattern) : Rpu14Pattern :=
  rpu14ClaimPattern 51 [sigs,defn] (rpu14PSig st sz c)

theorem rpu14DefPattern_value (sigs defn st sz c : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14DefPattern sigs defn st sz c).value ρ=rpu14Claim 51 [sigs.value ρ,defn.value ρ]
      (rpu14FrameList [st.value ρ,sz.value ρ,c.value ρ]) := by
  simp only [rpu14DefPattern,rpu14PSig,rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil]

def rpu14PContext : Rpu14Pattern :=
  rpu14PatternFrame [.stem .leaf,.leaf,.stem (.stem .leaf)]

def rpu14DefPlainRule : Rpu14Schema :=
  ⟨14,rpu14DefPattern (.var 0) (.fork .leaf (.var 1))
    (rpu14PAdd (.var 2) (rpu14PC 2)) (rpu14PAdd (.var 3) (.var 13)) (.var 12),
    [rpu14AnPattern (.var 0) rpu14PContext (.var 1) (.var 2) (.var 3) (.var 4),
     rpu14ClaimPattern 24 [.var 4] (rpu14PatternFrame [.var 5,.var 6]),
     rpu14ClaimPattern 24 [.var 6] (rpu14PatternFrame [.var 7,.var 8]),
     rpu14ClaimPattern 24 [.var 8] (rpu14PatternFrame [.var 9,.var 10]),
     rpu14ClaimPattern 0 [.var 7,.var 9] (.var 11),
     rpu14ClaimPattern 0 [.var 5,.var 9] (.var 12),
     rpu14ClaimPattern 26 [.var 11,rpu14PAdd rpu14PX (rpu14PC 1)] (.var 13)]⟩

def rpu14PFoldBound (p0 p1 p2 : Rpu14Pattern) (extra : Nat) : Rpu14Pattern :=
  rpu14PMul (rpu14PAdd (rpu14PMul (rpu14PC 2) rpu14PX) (rpu14PC 1))
    (rpu14PAdd (rpu14PAdd (rpu14PAdd p0 p1) p2) (rpu14PC extra))

def rpu14DefFoldRule : Rpu14Schema :=
  ⟨16,rpu14DefPattern (.var 0)
    (.fork (.stem .leaf) (.fork (.var 1) (.fork (.var 2) (.fork (.var 3)
      (.fork (.var 4) (.fork (.var 5) (.var 6)))))))
    (rpu14PFoldBound (.var 7) (.var 10) (.var 13) 40)
    (rpu14PFoldBound (.var 8) (.var 11) (.var 14) 1) (rpu14PatternNum 1),
    [rpu14ClaimPattern 18 [.var 0,.var 1] (rpu14PSig (.var 7) (.var 8) (.var 9)),
     rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PSig (.var 10) (.var 11) (.var 12)),
     rpu14ClaimPattern 18 [.var 0,.var 3] (rpu14PSig (.var 13) (.var 14) (.var 15)),
     rpu14ClaimPattern 4 [.var 9,rpu14PatternNum 1] (.stem .leaf),
     rpu14ClaimPattern 4 [.var 12,rpu14PatternNum 1] (.stem .leaf),
     rpu14ClaimPattern 4 [.var 15,rpu14PatternNum 1] (.stem .leaf)]⟩

def rpu14DefinitionRules : List Rpu14Schema := [rpu14DefPlainRule,rpu14DefFoldRule]

end Tree
end TreeCalculus
