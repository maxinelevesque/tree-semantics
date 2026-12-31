/-
# Literal compiler graph rules for every original expression

**`rpu14CompileRules`** declares exact environment-index and all six FO
compiler clauses. They use the real bracket-abstraction constructor patterns,
including both case closures and literal call indices, rather than an
extensionally equivalent compiler. **`rpu14CompGraph_code`** identifies the
typed graph's output with the actual original comp function.

Not proved here. Rule soundness/canonical generation, actual table/self-code
and entry construction, numeric resource roots and all-source admission
remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompilerPattern
import TreeCalculus.ReflPolyUniformCertAnalysisModel

namespace TreeCalculus
namespace Tree

def rpu14NthGraph (i out : Tree) : Prop := ∃ n, i=num n ∧ out=nthT n
def rpu14CompGraph (e out : Tree) : Prop := ∀ body : FO, e=rpu14FoCode body → out=comp body

theorem rpu14CompGraph_code (e : FO) (out : Tree) :
    rpu14CompGraph (rpu14FoCode e) out ↔ out=comp e := by
  constructor
  · intro h;exact h e rfl
  · intro h e' he
    have he' := rpu14Codec_injective _ _ rpu14FoDecode_code he
    subst e'
    exact h

def rpu14NthZeroRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 70 [.leaf] (rpu14PatternLiteral fstT),[]⟩
def rpu14NthSuccRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 70 [.stem (.var 0)] (rpu14PVarCompiler (.var 1)),
    [rpu14ClaimPattern 70 [.var 0] (.var 1)]⟩
def rpu14CompVarRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 71 [.fork .leaf (.var 0)] (rpu14PVarCompiler (.var 1)),
    [rpu14ClaimPattern 70 [.var 0] (.var 1)]⟩
def rpu14CompLeafRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 71 [.fork (.stem .leaf) .leaf] (.fork .leaf .leaf),[]⟩
def rpu14CompStemRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 71 [rpu14PFOStem (.var 0)] (rpu14PStemCompiler (.var 1)),
    [rpu14ClaimPattern 71 [.var 0] (.var 1)]⟩
def rpu14CompForkRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 71 [rpu14PFOFork (.var 0) (.var 1)] (rpu14PForkCompiler (.var 2) (.var 3)),
    [rpu14ClaimPattern 71 [.var 0] (.var 2),rpu14ClaimPattern 71 [.var 1] (.var 3)]⟩
def rpu14CompCaseRule : Rpu14Schema :=
  ⟨8,rpu14ClaimPattern 71 [rpu14PFOCase (.var 0) (.var 1) (.var 2) (.var 3)]
    (rpu14PCaseCompiler (.var 4) (.var 5) (.var 6) (.var 7)),
    [rpu14ClaimPattern 71 [.var 0] (.var 4),rpu14ClaimPattern 71 [.var 1] (.var 5),
     rpu14ClaimPattern 71 [.var 2] (.var 6),rpu14ClaimPattern 71 [.var 3] (.var 7)]⟩
def rpu14CompCallRule : Rpu14Schema :=
  ⟨3,rpu14ClaimPattern 71 [rpu14PFOCall (.var 0) (.var 1)] (rpu14PCallCompiler (.var 0) (.var 2)),
    [rpu14ClaimPattern 71 [.var 1] (.var 2)]⟩

def rpu14CompileRules : List Rpu14Schema :=
  [rpu14NthZeroRule,rpu14NthSuccRule,rpu14CompVarRule,rpu14CompLeafRule,rpu14CompStemRule,
   rpu14CompForkRule,rpu14CompCaseRule,rpu14CompCallRule]

end Tree
end TreeCalculus
