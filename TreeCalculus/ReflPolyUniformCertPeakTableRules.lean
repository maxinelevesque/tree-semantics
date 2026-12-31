/-
# Literal independent peak-definition and whole-table rule shapes

**`rpu14PeakDefinitionRules`** covers the exact original plain/fold peak
equations, including retained environments and accumulated fold results.
**`rpu14PeakTableRules`** authenticates every original signature and peak
extension in the complete independent table computation.

Not proved here. Graph soundness and canonical certificates for these finite
schemas, compiler/resource-root assembly and all-source admission remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakRules
import TreeCalculus.ReflPolyUniformCertDefRules
import TreeCalculus.ReflPolyUniformCertAppend

namespace TreeCalculus
namespace Tree

def rpu14PeakDefPattern (sigs peaks defn normal safe : Rpu14Pattern) : Rpu14Pattern :=
  rpu14ClaimPattern 61 [sigs,peaks,defn] (rpu14PPeak normal safe)

theorem rpu14PeakDefPattern_value (sigs peaks defn normal safe : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PeakDefPattern sigs peaks defn normal safe).value ρ=rpu14Claim 61
      [sigs.value ρ,peaks.value ρ,defn.value ρ] (rpu14FrameList [normal.value ρ,safe.value ρ]) := by
  simp only [rpu14PeakDefPattern,rpu14PPeak,rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil]

def rpu14PeakDefPlainRule : Rpu14Schema :=
  ⟨7,rpu14PeakDefPattern (.var 0) (.var 1) (.fork .leaf (.var 2))
    (rpu14PAdd (.var 3) (.var 5)) (.var 6),
    [rpu14PeakAnPattern (.var 0) (.var 1) rpu14PContext (.var 2) (.var 3) (.var 4),
     rpu14ClaimPattern 26 [.var 4,rpu14PAdd (rpu14PMul (rpu14PC 2) rpu14PX) (rpu14PC 5)] (.var 5),
     rpu14ClaimPattern 1 [rpu14PatternNum 2,.var 4] (.var 6)]⟩

def rpu14PFoldZ (z0 z1 z2 : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PAdd (rpu14PAdd (rpu14PAdd z0 z1) z2) (rpu14PC 1)
def rpu14PPeakFoldA (p0 p1 p2 : Rpu14Pattern) : Rpu14Pattern :=
  rpu14PAdd (rpu14PAdd (rpu14PAdd p0 p1) p2)
    (rpu14PAdd (rpu14PMul (rpu14PC 20) rpu14PX) (rpu14PC 100))

def rpu14PeakDefFoldRule : Rpu14Schema :=
  ⟨26,rpu14PeakDefPattern (.var 0) (.var 1)
    (.fork (.stem .leaf) (.fork (.var 2) (.fork (.var 3) (.fork (.var 4)
      (.fork (.var 5) (.fork (.var 6) (.var 7)))))))
    (rpu14PAdd
      (rpu14PMul (rpu14PMul (rpu14PAdd (rpu14PMul (rpu14PC 2) rpu14PX) (rpu14PC 1))
        (.fork .leaf (.var 25))) (rpu14PFoldZ (.var 8) (.var 9) (.var 10)))
      (rpu14PPeakFoldA (.var 16) (.var 18) (.var 20))) (.var 25),
    [rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PSig (.var 11) (.var 8) (.var 13)),
     rpu14ClaimPattern 18 [.var 0,.var 3] (rpu14PSig (.var 12) (.var 9) (.var 14)),
     rpu14ClaimPattern 18 [.var 0,.var 4] (rpu14PSig (.var 15) (.var 10) (.var 22)),
     rpu14ClaimPattern 18 [.var 1,.var 2] (rpu14PPeak (.var 16) (.var 17)),
     rpu14ClaimPattern 18 [.var 1,.var 3] (rpu14PPeak (.var 18) (.var 19)),
     rpu14ClaimPattern 18 [.var 1,.var 4] (rpu14PPeak (.var 20) (.var 21)),
     rpu14ClaimPattern 0 [.var 17,.var 19] (.var 23),
     rpu14ClaimPattern 0 [.var 23,.var 21] (.var 24),
     rpu14ClaimPattern 0 [.var 24,rpu14PatternNum 10] (.var 25)]⟩

def rpu14PeakDefinitionRules : List Rpu14Schema := [rpu14PeakDefPlainRule,rpu14PeakDefFoldRule]

def rpu14PeakCheckNilRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 62 [.var 0,.var 1,.leaf] (.var 1),[]⟩
def rpu14PeakCheckConsRule : Rpu14Schema :=
  ⟨9,rpu14ClaimPattern 62 [.var 0,.var 1,.fork (.var 2) (.var 3)] (.var 8),
    [rpu14ClaimPattern 51 [.var 0,.var 2] (.var 4),
     rpu14ClaimPattern 61 [.var 0,.var 1,.var 2] (.var 5),
     rpu14ClaimPattern 27 [.var 0,rpu14PatternFrame [.var 4]] (.var 6),
     rpu14ClaimPattern 27 [.var 1,rpu14PatternFrame [.var 5]] (.var 7),
     rpu14ClaimPattern 62 [.var 6,.var 7,.var 3] (.var 8)]⟩
def rpu14PeakCheckRootRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 63 [.var 0] (.var 1),[rpu14ClaimPattern 62 [.leaf,.leaf,.var 0] (.var 1)]⟩
def rpu14PeakTableRules : List Rpu14Schema := [rpu14PeakCheckNilRule,rpu14PeakCheckConsRule,rpu14PeakCheckRootRule]

end Tree
end TreeCalculus
