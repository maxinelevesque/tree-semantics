/-
# Literal program, selector, finite self-knot and final entry rules

**`rpu14BodyCodeRules`** includes plain bodies and every original fold
descent-mode combination through exact symbolic-index quotation.
**`rpu14ProgramRules`** authenticates the complete FO table, body closures,
selector, actual finite self-application wrapper and literal final fxEntry.
The entry's body is authenticated by an actual indexed table lookup.

Not proved here. Graph soundness/canonical generation, numeric resource
roots and complete all-source interpreter admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileQuote
import TreeCalculus.ReflPolyUniformCertAppend

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14BodyPlainRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 74 [.fork .leaf (.var 0),.var 1]
    (rpu14PFOCase (.fork .leaf .leaf) (.fork (.stem .leaf) .leaf) (.fork (.stem .leaf) .leaf) (.var 0)),[]⟩

def rpu14BodyFoldRule (ms ml mr : RptMode) : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 74
    [.fork (.stem .leaf) (.fork (.var 1) (.fork (.var 2) (.fork (.var 3)
      (.fork (rpu14PatternLiteral (rpu14ModeCode ms))
        (.fork (rpu14PatternLiteral (rpu14ModeCode ml)) (rpu14PatternLiteral (rpu14ModeCode mr))))))),.var 0]
    (rpu14PFoCode rpu14FourPatterns (rptFoldBody 0 1 2 3 ms ml mr)),[]⟩

def rpu14BodyCodeRules : List Rpu14Schema := rpu14BodyPlainRule::
  rpu14Modes.flatMap (fun ms => rpu14Modes.flatMap (fun ml => rpu14Modes.map (fun mr => rpu14BodyFoldRule ms ml mr)))

def rpu14BodyClosureRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 72 [.var 0] (rpu14PBody (.var 1)),[rpu14ClaimPattern 71 [.var 0] (.var 1)]⟩
def rpu14SelectorNilRule : Rpu14Schema := ⟨0,rpu14ClaimPattern 73 [.leaf] .leaf,[]⟩
def rpu14SelectorConsRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 73 [rpu14VectorConsPattern (.var 0) (.var 1)]
    (.fork (.fork (.var 2) (.var 3)) .leaf),
    [rpu14ClaimPattern 72 [.var 0] (.var 2),rpu14ClaimPattern 73 [.var 1] (.var 3)]⟩
def rpu14ProgramAuxNilRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 75 [.leaf,.var 0] .leaf,[]⟩
def rpu14ProgramAuxConsRule : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern 75 [.fork (.var 0) (.var 1),.var 2]
    (rpu14VectorConsPattern (.var 3) (.var 5)),
    [rpu14ClaimPattern 74 [.var 0,.var 2] (.var 3),
     rpu14ClaimPattern 0 [.var 2,rpu14PatternNum 1] (.var 4),
     rpu14ClaimPattern 75 [.var 1,.var 4] (.var 5)]⟩
def rpu14ProgramRootRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 76 [.var 0] (.var 1),[rpu14ClaimPattern 75 [.var 0,.leaf] (.var 1)]⟩
def rpu14SelfCodeRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 77 [.var 0] (rpu14PSelf (.var 1)),[rpu14ClaimPattern 73 [.var 0] (.var 1)]⟩
def rpu14EntryCodeRule : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern 78 [.var 0,.var 1] (rpu14PEntry (.var 3) (.var 5)),
    [rpu14ClaimPattern 76 [.var 0] (.var 2),rpu14ClaimPattern 77 [.var 2] (.var 3),
     rpu14ClaimPattern 18 [.var 2,.var 1] (.var 4),rpu14ClaimPattern 71 [.var 4] (.var 5)]⟩

def rpu14ProgramRules : List Rpu14Schema :=
  [rpu14BodyClosureRule,rpu14SelectorNilRule,rpu14SelectorConsRule,rpu14ProgramAuxNilRule,
   rpu14ProgramAuxConsRule,rpu14ProgramRootRule,rpu14SelfCodeRule,rpu14EntryCodeRule]

end Tree
end TreeCalculus
