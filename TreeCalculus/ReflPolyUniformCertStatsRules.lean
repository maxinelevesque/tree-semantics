/-
# Finite source-only numeric and compiler-size certificate rules

**`rpu14StatsRules`** authenticates polynomial degrees and coefficients,
actual tree sizes, variable-index maxima and complete program table costs.
**`rpu14OmegaRule`** names the literal untied compiler wrapper whose full
size is charged by the source resource bound. No rule inspects a runtime
input or assumes an execution trace.

Not proved here. Soundness, canonical numeric certificates and the final
resource-root/admission theorem remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertProgramModel
import TreeCalculus.ReflPolyUniformCertPolyOps
import TreeCalculus.ReflPolyUniformCertSyntax
import TreeCalculus.ReflPolyUniformSourceResource

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14StatsPair (a b : Tree) : Tree := rpu14FrameList [a,b]
def rpu14PStatsPair (a b : Rpu14Pattern) : Rpu14Pattern :=
  rpu14VectorConsPattern a (rpu14VectorConsPattern b .leaf)

theorem rpu14PStatsPair_value (a b : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PStatsPair a b).value ρ=rpu14StatsPair (a.value ρ) (b.value ρ) := by rfl

theorem rpu14StatsPair_fields {a b c d : Tree}
    (h : rpu14StatsPair a b=rpu14StatsPair c d) : a=c ∧ b=d :=
  ⟨(Tree.fork.inj (Tree.fork.inj h).1).2,
   (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj h).2).1).2⟩

def rpu14PolyStatsGraph (code out : Tree) : Prop :=
  ∃ p : RptPoly, code=rpu14PolyCode p ∧ out=rpu14StatsPair (num p.deg) (num p.coef)
def rpu14FoStatsGraph (code out : Tree) : Prop :=
  ∃ e : FO, code=rpu14FoCode e ∧ out=num (rptMaxVar e)
def rpu14ProgramStatsGraph (code out : Tree) : Prop :=
  ∃ P : List FO, code=rpu14ProgramCode P ∧ out=rpu14StatsPair (num P.length) (num (rptVmax P))
def rpu14OmegaGraph (code out : Tree) : Prop :=
  ∀ P : List FO, code=rpu14ProgramCode P → out=rpu14CompilerOmega P

def rpu14SizeLeafRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 80 [.leaf] (rpu14PatternNum 1),[]⟩
def rpu14SizeStemRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 80 [.stem (.var 0)] (.stem (.var 1)),
    [rpu14ClaimPattern 80 [.var 0] (.var 1)]⟩
def rpu14SizeForkRule : Rpu14Schema :=
  ⟨5,rpu14ClaimPattern 80 [.fork (.var 0) (.var 1)] (.stem (.var 4)),
    [rpu14ClaimPattern 80 [.var 0] (.var 2),rpu14ClaimPattern 80 [.var 1] (.var 3),
      rpu14ClaimPattern 0 [.var 2,.var 3] (.var 4)]⟩

def rpu14PolyConstStatsRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 81 [.fork .leaf (.var 0)] (rpu14PStatsPair .leaf (.var 0)),
    [rpu14WellPattern 40 (.var 0)]⟩
def rpu14PolyXStatsRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 81 [rpu14PX] (rpu14PStatsPair (rpu14PatternNum 1) (rpu14PatternNum 1)),[]⟩
def rpu14PolyAddStatsRule : Rpu14Schema :=
  ⟨8,rpu14ClaimPattern 81 [rpu14PAdd (.var 0) (.var 1)] (rpu14PStatsPair (.var 6) (.var 7)),
    [rpu14ClaimPattern 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)),
     rpu14ClaimPattern 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)),
     rpu14ClaimPattern 3 [.var 2,.var 4] (.var 6),rpu14ClaimPattern 0 [.var 3,.var 5] (.var 7)]⟩
def rpu14PolyMulStatsRule : Rpu14Schema :=
  ⟨8,rpu14ClaimPattern 81 [rpu14PMul (.var 0) (.var 1)] (rpu14PStatsPair (.var 6) (.var 7)),
    [rpu14ClaimPattern 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)),
     rpu14ClaimPattern 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)),
     rpu14ClaimPattern 0 [.var 2,.var 4] (.var 6),rpu14ClaimPattern 1 [.var 3,.var 5] (.var 7)]⟩
def rpu14PolyCompStatsRule : Rpu14Schema :=
  ⟨10,rpu14ClaimPattern 81 [rpu14PComp (.var 0) (.var 1)] (rpu14PStatsPair (.var 6) (.var 7)),
    [rpu14ClaimPattern 81 [.var 0] (rpu14PStatsPair (.var 2) (.var 3)),
     rpu14ClaimPattern 81 [.var 1] (rpu14PStatsPair (.var 4) (.var 5)),
     rpu14ClaimPattern 1 [.var 2,.var 4] (.var 6),
     rpu14ClaimPattern 0 [.var 5,rpu14PatternNum 1] (.var 8),
     rpu14ClaimPattern 2 [.var 8,.var 2] (.var 9),rpu14ClaimPattern 1 [.var 3,.var 9] (.var 7)]⟩

def rpu14FoVarStatsRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 82 [.fork .leaf (.var 0)] (.var 0),[rpu14WellPattern 40 (.var 0)]⟩
def rpu14FoLeafStatsRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 82 [.fork (.stem .leaf) .leaf] .leaf,[]⟩
def rpu14FoStemStatsRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 82 [rpu14PFOStem (.var 0)] (.var 1),[rpu14ClaimPattern 82 [.var 0] (.var 1)]⟩
def rpu14FoForkStatsRule : Rpu14Schema :=
  ⟨5,rpu14ClaimPattern 82 [rpu14PFOFork (.var 0) (.var 1)] (.var 4),
    [rpu14ClaimPattern 82 [.var 0] (.var 2),rpu14ClaimPattern 82 [.var 1] (.var 3),
      rpu14ClaimPattern 3 [.var 2,.var 3] (.var 4)]⟩
def rpu14FoCaseStatsRule : Rpu14Schema :=
  ⟨11,rpu14ClaimPattern 82 [rpu14PFOCase (.var 0) (.var 1) (.var 2) (.var 3)] (.var 10),
    [rpu14ClaimPattern 82 [.var 0] (.var 4),rpu14ClaimPattern 82 [.var 1] (.var 5),
     rpu14ClaimPattern 82 [.var 2] (.var 6),rpu14ClaimPattern 82 [.var 3] (.var 7),
     rpu14ClaimPattern 3 [.var 4,.var 5] (.var 8),rpu14ClaimPattern 3 [.var 6,.var 7] (.var 9),
     rpu14ClaimPattern 3 [.var 8,.var 9] (.var 10)]⟩
def rpu14FoCallStatsRule : Rpu14Schema :=
  ⟨3,rpu14ClaimPattern 82 [rpu14PFOCall (.var 0) (.var 1)] (.var 2),
    [rpu14WellPattern 40 (.var 0),rpu14ClaimPattern 82 [.var 1] (.var 2)]⟩

def rpu14ProgramNilStatsRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 83 [.leaf] (rpu14PStatsPair .leaf .leaf),[]⟩
def rpu14ProgramConsStatsRule : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern 83 [rpu14VectorConsPattern (.var 0) (.var 1)]
    (rpu14PStatsPair (.stem (.var 3)) (.var 5)),
    [rpu14ClaimPattern 82 [.var 0] (.var 2),
     rpu14ClaimPattern 83 [.var 1] (rpu14PStatsPair (.var 3) (.var 4)),
     rpu14ClaimPattern 3 [.var 2,.var 4] (.var 5)]⟩

def rpu14POmegaTable (table : Rpu14Pattern) : Rpu14Pattern :=
  rpu14POmega (rpu14PLam rpu14PEmpty (rpu14PAbs
    (.app (.app (.const table) (.var none)) (.var (some none)))))
def rpu14OmegaRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 79 [.var 0] (rpu14POmegaTable (.var 1)),
    [rpu14ClaimPattern 73 [.var 0] (.var 1)]⟩

def rpu14StatsRules : List Rpu14Schema :=
  [rpu14SizeLeafRule,rpu14SizeStemRule,rpu14SizeForkRule,
   rpu14PolyConstStatsRule,rpu14PolyXStatsRule,rpu14PolyAddStatsRule,rpu14PolyMulStatsRule,rpu14PolyCompStatsRule,
   rpu14FoVarStatsRule,rpu14FoLeafStatsRule,rpu14FoStemStatsRule,rpu14FoForkStatsRule,rpu14FoCaseStatsRule,rpu14FoCallStatsRule,
   rpu14ProgramNilStatsRule,rpu14ProgramConsStatsRule,rpu14OmegaRule]

end Tree
end TreeCalculus
