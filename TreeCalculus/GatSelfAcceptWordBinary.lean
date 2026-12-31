/-
# Actual fixed-budget binary decoder action at successor fuel

A recognized binary node supplies actual predecessor recognition proofs
for both children. The already constructed internal stability recursor
then raises both child actions to the parent's same global budget.

* **`gsa14WordBinarySucc`**: actual identity of the successor decoder and
  its two-child composition, with both child actions at that same fuel.

Not proved here. The zero/successor universal binary-action eliminator,
uniform numeric certificate soundness, or arbitrary-code inversion.
-/
import TreeCalculus.GatSelfAcceptWordChildren

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n t z : Tm}

def gsa14WordBinarySucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14MonTOKI g (giSucc g n) t))
    (v : gsa14BoolProof g (gsa14FragBinary (gskAlgT g) t)) :
    gsa14NatEq g (gsa14WordDecI g (giSucc g n) t z)
      (gsa14WordMulAct g (gsa14WordFun g (giSucc g n))
        (gsa14FragLeft (gskAlgT g) t) (gsa14FragRight (gskAlgT g) t) z) := by
  have ha := ginT_hd hg (gskT_R hg (gskT_half hg ht))
  have hb := ginT_hd hg (ginT_tl hg (gskT_R hg (gskT_half hg ht)))
  let pKids := gsa14WordBinaryChildren hg hn ht p v
  let eStep := gsa14WordTZBinary hg (gsa14WordFun_typed hg hn) ht hz v
  let eSame := gsa14NatImpApply hg
    (gsa14WordStableMul hg hn ha hb hz (gsa14WordStableInd_typed hg hn)) pKids.typed
  exact gsa14NatEqTrans hg (gsa14NatEqTrans hg (gsa14WordDecSuccId hg hn ht hz) eStep)
    (gsa14NatEqSymm hg eSame)

end
end Gat
end TreeCalculus
