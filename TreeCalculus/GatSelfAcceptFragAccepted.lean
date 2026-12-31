/-
# One closed internal soundness term with actual whole-checker acceptance

The premise conjoins acceptance by the actual whole numeric checker at
`Examples.Mon.pres` with the restricted original numeric grammar. The
latter mentions only original tags, contexts, indices and syntax budgets.
The conclusion is an actual internal identity of the two word actions for
every suffix, with the same fixed global syntax budget.

* **`gsa14FragAcceptedPf_typed`**: one closed internal term proves the
  whole-checker-and-syntactic-validity soundness implication for every
  numeric proof fuel, syntax budget, original problem and suffix.

Not proved here. An implication from unrestricted whole-checker acceptance
alone. Arbitrary numeric term-code inversion is supplied separately by
`GatSelfAcceptMonSyntaxInvert`; the faithful ordered-word connection is the
original-code decoder theorem, not a premise of this internal proof.
-/
import TreeCalculus.GatSelfAcceptFragSoundInd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14FragAcceptedF (g n m x z : Tm) : Tm :=
  gsa14NatImpF g
    (gskAnd (gskAlgT g) (gskApB g (gskChkI g n (giNum g (gskCodePres Examples.Mon.pres))) x)
      (gsa14FragValidI g n m x))
    (gsa14WordDecI g m (gsa14FragEqLeft (gskAlgT g) x) z)
    (gsa14WordDecI g m (gsa14FragEqRight (gskAlgT g) x) z)

def gsa14FragAcceptedCore {g n m x z : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hm : GinT m (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatImp g
      (gskAnd (gskAlgT g) (gskApB g (gskChkI g n (giNum g (gskCodePres Examples.Mon.pres))) x)
        (gsa14FragValidI g n m x))
      (gsa14WordDecI g m (gsa14FragEqLeft (gskAlgT g) x) z)
      (gsa14WordDecI g m (gsa14FragEqRight (gskAlgT g) x) z) := by
  have hC := gskT_apB hg (gskT_chk hg hn (ginT_num hg (gskCodePres Examples.Mon.pres))) hx
  let w := gsa14FragSoundIH hg hn hm hx hz (gsa14FragSoundInd_typed hg hn)
  let pre : gsa14MonoWitness g
      (gskAnd (gskAlgT g) (gskApB g (gskChkI g n (giNum g (gskCodePres Examples.Mon.pres))) x)
        (gsa14FragValidI g n m x)) (gsa14FragValidI g n m x) :=
    ⟨gskT_ifB hg hC w.guard (ginT_false hg), w.guard,
      gsa14AndRight g (gskApB g (gskChkI g n (giNum g (gskCodePres Examples.Mon.pres))) x)
        (gsa14FragValidI g n m x), gsa14AndRight_typed hg hC w.guard⟩
  exact gsa14NatImpPre hg pre w

/-- The exact canonical four-binder body is shared by the term and its typing. -/
def gsa14FragAcceptedBody :
    gsa14NatImp (gsiG4 Examples.TT.emp)
      (gskAnd (gskAlgT (gsiG4 Examples.TT.emp))
        (gskApB (gsiG4 Examples.TT.emp)
          (gskChkI (gsiG4 Examples.TT.emp) (gsiV4a Examples.TT.emp)
            (giNum (gsiG4 Examples.TT.emp) (gskCodePres Examples.Mon.pres))) (gsiV4c Examples.TT.emp))
        (gsa14FragValidI (gsiG4 Examples.TT.emp) (gsiV4a Examples.TT.emp) (gsiV4b Examples.TT.emp) (gsiV4c Examples.TT.emp)))
      (gsa14WordDecI (gsiG4 Examples.TT.emp) (gsiV4b Examples.TT.emp)
        (gsa14FragEqLeft (gskAlgT (gsiG4 Examples.TT.emp)) (gsiV4c Examples.TT.emp)) (gsiV4d Examples.TT.emp))
      (gsa14WordDecI (gsiG4 Examples.TT.emp) (gsiV4b Examples.TT.emp)
        (gsa14FragEqRight (gskAlgT (gsiG4 Examples.TT.emp)) (gsiV4c Examples.TT.emp)) (gsiV4d Examples.TT.emp)) :=
  let h0 := ginT_emp
  let h1 := ginT_NE h0
  let h2 := ginT_NE h1
  let h3 := ginT_NE h2
  let h4 := ginT_NE h3
  let hn := gseT_WN h3 (gseT_WN h2 (gseT_WN h1 (ginT_qN h0)))
  let hm := gseT_WN h3 (gseT_WN h2 (ginT_qN h1))
  let hx := gseT_WN h3 (ginT_qN h2)
  let hz := ginT_qN h3
  gsa14FragAcceptedCore (g := gsiG4 Examples.TT.emp) (n := gsiV4a Examples.TT.emp)
    (m := gsiV4b Examples.TT.emp) (x := gsiV4c Examples.TT.emp) (z := gsiV4d Examples.TT.emp) h4 hn hm hx hz

def gsa14FragAcceptedPf : Tm :=
  gsiLam4 gsa14FragAcceptedF (fun _ _ _ _ _ => gsa14FragAcceptedBody.term) Examples.TT.emp

def gsa14FragAcceptedTy : Tm := gsiAll4 gsa14FragAcceptedF Examples.TT.emp

theorem gsa14FragAcceptedPf_typed :
    GinT gsa14FragAcceptedPf (TmS Examples.TT.emp gsa14FragAcceptedTy) := by
  have h0 := ginT_emp
  have h1 := ginT_NE h0
  have h2 := ginT_NE h1
  have h3 := ginT_NE h2
  have h4 := ginT_NE h3
  have hF := gsa14NatImpF_typed h4 gsa14FragAcceptedBody.guard
    gsa14FragAcceptedBody.left gsa14FragAcceptedBody.right
  have hF3 := ginT_pi h3 (ginT_nat h3) hF
  have hF2 := ginT_pi h2 (ginT_nat h2) hF3
  exact ginT_lam h0 (ginT_nat h0) (ginT_pi h1 (ginT_nat h1) hF2)
    (ginT_lam h1 (ginT_nat h1) hF2 (ginT_lam h2 (ginT_nat h2) hF3
      (ginT_lam h3 (ginT_nat h3) hF gsa14FragAcceptedBody.typed)))

end Gat
end TreeCalculus
