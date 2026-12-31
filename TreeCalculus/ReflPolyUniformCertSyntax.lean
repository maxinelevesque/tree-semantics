/-
# Concrete finite syntax rules for every original source construct

**`rpu14WellPattern_value`** gives the exact literal claim made by each
well-formedness rule. The fifteen schemas include unary indices, all three
fold modes, every FO constructor, ordinary and fold definitions, and whole
source tables. Their premises authenticate every variable field through
literal smaller syntax certificates.

Not proved here. Rule soundness and canonical accepted syntax-certificate
generation are separate obligations from this finite rule declaration.
-/
import TreeCalculus.ReflPolyUniformCertTypes

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rpu14WellPattern (tag : Nat) (t : Rpu14Pattern) : Rpu14Pattern :=
  rpu14ClaimPattern tag [t] (.stem .leaf)

theorem rpu14WellPattern_value (tag : Nat) (t : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14WellPattern tag t).value ρ=rpu14Claim tag [t.value ρ] (stem leaf) := by
  simp only [rpu14WellPattern,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]

def rpu14SyntaxNumZero : Rpu14Schema := ⟨0,rpu14WellPattern 40 .leaf,[]⟩
def rpu14SyntaxNumSucc : Rpu14Schema :=
  ⟨1,rpu14WellPattern 40 (.stem (.var 0)),[rpu14WellPattern 40 (.var 0)]⟩

def rpu14SyntaxMode (m : Nat) : Rpu14Schema := ⟨0,rpu14WellPattern 41 (rpu14PatternNum m),[]⟩

def rpu14SyntaxFoVar : Rpu14Schema :=
  ⟨1,rpu14WellPattern 42 (.fork .leaf (.var 0)),[rpu14WellPattern 40 (.var 0)]⟩
def rpu14SyntaxFoLeaf : Rpu14Schema :=
  ⟨0,rpu14WellPattern 42 (.fork (.stem .leaf) .leaf),[]⟩
def rpu14SyntaxFoStem : Rpu14Schema :=
  ⟨1,rpu14WellPattern 42 (.fork (rpu14PatternNum 2) (.var 0)),[rpu14WellPattern 42 (.var 0)]⟩
def rpu14SyntaxFoFork : Rpu14Schema :=
  ⟨2,rpu14WellPattern 42 (.fork (rpu14PatternNum 3) (.fork (.var 0) (.var 1))),
    [rpu14WellPattern 42 (.var 0),rpu14WellPattern 42 (.var 1)]⟩
def rpu14SyntaxFoCase : Rpu14Schema :=
  ⟨4,rpu14WellPattern 42 (.fork (rpu14PatternNum 4) (.fork (.var 0) (.fork (.var 1) (.fork (.var 2) (.var 3))))),
    [rpu14WellPattern 42 (.var 0),rpu14WellPattern 42 (.var 1),
      rpu14WellPattern 42 (.var 2),rpu14WellPattern 42 (.var 3)]⟩
def rpu14SyntaxFoCall : Rpu14Schema :=
  ⟨2,rpu14WellPattern 42 (.fork (rpu14PatternNum 5) (.fork (.var 0) (.var 1))),
    [rpu14WellPattern 40 (.var 0),rpu14WellPattern 42 (.var 1)]⟩

def rpu14SyntaxDefPlain : Rpu14Schema :=
  ⟨1,rpu14WellPattern 43 (.fork .leaf (.var 0)),[rpu14WellPattern 42 (.var 0)]⟩
def rpu14SyntaxDefFold : Rpu14Schema :=
  ⟨6,rpu14WellPattern 43 (.fork (.stem .leaf) (.fork (.var 0) (.fork (.var 1) (.fork (.var 2)
    (.fork (.var 3) (.fork (.var 4) (.var 5))))))),
    [rpu14WellPattern 40 (.var 0),rpu14WellPattern 40 (.var 1),rpu14WellPattern 40 (.var 2),
      rpu14WellPattern 41 (.var 3),rpu14WellPattern 41 (.var 4),rpu14WellPattern 41 (.var 5)]⟩

def rpu14SyntaxDefsNil : Rpu14Schema := ⟨0,rpu14WellPattern 44 .leaf,[]⟩
def rpu14SyntaxDefsCons : Rpu14Schema :=
  ⟨2,rpu14WellPattern 44 (.fork (.var 0) (.var 1)),
    [rpu14WellPattern 43 (.var 0),rpu14WellPattern 44 (.var 1)]⟩

def rpu14SyntaxRules : List Rpu14Schema :=
  [rpu14SyntaxNumZero,rpu14SyntaxNumSucc,rpu14SyntaxMode 0,rpu14SyntaxMode 1,rpu14SyntaxMode 2,
    rpu14SyntaxFoVar,rpu14SyntaxFoLeaf,rpu14SyntaxFoStem,rpu14SyntaxFoFork,rpu14SyntaxFoCase,rpu14SyntaxFoCall,
    rpu14SyntaxDefPlain,rpu14SyntaxDefFold,rpu14SyntaxDefsNil,rpu14SyntaxDefsCons]

end Tree
end TreeCalculus
