/-
# Actual weakening and composition of numeric word proof functions

These constructors retain explicit substitution, lambda and application
terms. They are used to assemble the syntax-guarded local monoid laws.

* **`gsa14NatEqSub`**: reindex an actual natural identity proof.
* **`gsa14NatImpConst`**: an already constructed identity gives an actual
  constant proof function over any syntactic guard.
* **`gsa14NatImpPre`**: compose an actual Boolean implication with an actual
  syntax-guard-to-numeric-identity function.

Not proved here. Numeric fragment certificate soundness or arbitrary-code
grammar inversion.
-/
import TreeCalculus.GatSelfAcceptWordTransport

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s p q a b : Tm}

def gsa14NatEqSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (w : gsa14NatEq d a b) : gsa14NatEq g (gsa14SN g d s a) (gsa14SN g d s b) :=
  ⟨gslT_subN hg hd hs w.left, gslT_subN hg hd hs w.right,
    tmSub g d (gseIdN d a b) w.term s,
    ginConv hg (ginT_tmSub hg hd (ginT_id hd (ginT_nat hd) w.left w.right) w.typed hs)
      (ginS_idSubN hg hd hs w.left w.right)⟩

def gsa14NatImpConst (hg : GinT g Con) (hp : GinT p (TmS g (ginBo g)))
    (w : gsa14NatEq g a b) : gsa14NatImp g p a b :=
  gsa14NatImpIntro hg hp w.left w.right
    (gsa14NatEqSub (ginT_ext hg (gsa14Truth_typed hg hp)) hg (ginT_p hg (gsa14Truth_typed hg hp)) w)

/-- Composition uses actual internal functions beneath the guard's lambda. -/
def gsa14NatImpPre (hg : GinT g Con) (m : gsa14MonoWitness g p q)
    (w : gsa14NatImp g q a b) : gsa14NatImp g p a b := by
  have hP := gsa14Truth_typed hg m.left
  have hE := ginT_ext hg hP
  have hp := ginT_p hg hP
  have hPW := gslT_subB hE hg hp m.left
  have hQW := gslT_subB hE hg hp m.right
  have hInput := ginConv hE (ginT_q hg hP) (gsa14Truth_sub hE hg hp m.left)
  have hM := ginConv hE (ginT_tmSub hE hg (gsa14MonoF_typed hg m.left m.right) m.typed hp)
    (gsa14MonoF_sub hE hg hp m.left m.right)
  have hMid := gseT_aplA hE (gsa14Truth_typed hE hPW) (gsa14Truth_typed hE hQW) hM hInput
  have wSub := gsa14NatImpSub hE hg hp w
  exact gsa14NatImpIntro hg m.left w.left w.right (gsa14NatImpApply hE wSub hMid)

end
end Gat
end TreeCalculus
