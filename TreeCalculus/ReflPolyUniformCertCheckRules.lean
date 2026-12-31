/-
# Literal original whole-table checking rules

**`rpu14CheckRules`** declares the exact empty/cons checker recursion and
the empty-prefix root. The cons rule authenticates the actual definition
signature, literal framed earlier-table extension and recursive checker
claim. No signature table is accepted merely because it is supplied.

Not proved here. These schemas need graph soundness and canonical accepted
certificates, followed by peak/compiler/resource-root admission and hierarchy.
-/
import TreeCalculus.ReflPolyUniformCertDefRules
import TreeCalculus.ReflPolyUniformCertAppend

namespace TreeCalculus
namespace Tree

def rpu14CheckNilRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 52 [.var 0,.leaf] (.var 0),[]⟩
def rpu14CheckConsRule : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern 52 [.var 0,.fork (.var 1) (.var 2)] (.var 5),
    [rpu14ClaimPattern 51 [.var 0,.var 1] (.var 3),
     rpu14ClaimPattern 27 [.var 0,rpu14PatternFrame [.var 3]] (.var 4),
     rpu14ClaimPattern 52 [.var 4,.var 2] (.var 5)]⟩
def rpu14CheckRootRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 53 [.var 0] (.var 1),[rpu14ClaimPattern 52 [.leaf,.var 0] (.var 1)]⟩
def rpu14CheckRules : List Rpu14Schema := [rpu14CheckNilRule,rpu14CheckConsRule,rpu14CheckRootRule]

end Tree
end TreeCalculus
