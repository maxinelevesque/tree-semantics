/-
# Actual identity operations beneath syntactic proof guards

The constructors weaken and apply the given actual proof functions beneath
an explicit guard lambda. Endpoint identities are transported with `J`.

* **`gsa14NatImpEndpoints`**: change both numeric endpoints using actual
  identity proofs without promoting them to judgemental equations.
* **`gsa14NatImpSymm`**: reverse an actual guarded numeric identity proof.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordProof

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g p a b a' b' : Tm}

def gsa14NatImpEndpoints (hg : GinT g Con) (w : gsa14NatImp g p a b)
    (ea : gsa14NatEq g a a') (eb : gsa14NatEq g b b') : gsa14NatImp g p a' b' := by
  have hA := gsa14Truth_typed hg w.guard
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hInput := ginConv hE (ginT_q hg hA) (gsa14Truth_sub hE hg hp w.guard)
  let eA := gsa14NatEqSub hE hg hp ea
  let eB := gsa14NatEqSub hE hg hp eb
  let eW := gsa14NatImpApply hE (gsa14NatImpSub hE hg hp w) hInput
  exact gsa14NatImpIntro hg w.guard ea.right eb.right
    (gsa14NatEqTrans hE (gsa14NatEqSymm hE eA) (gsa14NatEqTrans hE eW eB))

def gsa14NatImpSymm (hg : GinT g Con) (w : gsa14NatImp g p a b) : gsa14NatImp g p b a := by
  have hA := gsa14Truth_typed hg w.guard
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hInput := ginConv hE (ginT_q hg hA) (gsa14Truth_sub hE hg hp w.guard)
  exact gsa14NatImpIntro hg w.guard w.right w.left
    (gsa14NatEqSymm hE (gsa14NatImpApply hE (gsa14NatImpSub hE hg hp w) hInput))

end
end Gat
end TreeCalculus
