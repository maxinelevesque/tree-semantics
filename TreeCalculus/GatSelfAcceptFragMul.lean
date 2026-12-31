/-
# Actual multiplication-congruence action from the internal certificate IH

Both recursive original equation certificates are applied inside the object
theory, at the required suffixes and unchanged global syntax budget. Actual
`J` congruence transports the remaining right-child suffix.

* **`gsa14FragMulAction`**: from the literal original multiplication-rule
  guards and universal internal IH, construct its actual action identity.

Not proved here. The completed numeric certificate induction or
arbitrary-code syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragIH
import TreeCalculus.GatSelfAcceptWordAction

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m a b dp z h : Tm}

def gsa14FragMulGuards (g n m a b dp : Tm) : List Tm :=
  let G := gskAlgT g
  let ds1 := G.r dp
  let ds2 := G.r (G.r (G.r ds1))
  [gsa14FragBinary G a, gsa14FragBinary G b,
    G.eq (G.l dp) (G.num 20), G.eq (G.l (G.r ds1)) (G.num 20), G.eq (G.l ds2) (G.num 19),
    gsa14FragValidI g n m (gsa14FragProblem G (gsa14FragLeft G a) (gsa14FragLeft G b) (G.l ds1)),
    gsa14FragValidI g n m (gsa14FragProblem G (gsa14FragRight G a) (gsa14FragRight G b) (G.l (G.r (G.r ds1))))]

theorem gsa14FragMulGuards_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g))) :
    ∀ q, q ∈ gsa14FragMulGuards g n m a b dp → GinT q (TmS g (ginBo g)) := by
  have hD1 := gskT_R hg hdp
  have hD2 := gskT_R hg hD1
  have hD3 := gskT_R hg hD2
  have hD4 := gskT_R hg hD3
  intro q hq
  simp only [gsa14FragMulGuards] at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact gsa14FragBinary_typed hg ha
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact gsa14FragBinary_typed hg hb
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact ginT_eq hg (gskT_L hg hdp) (ginT_num hg 20)
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact ginT_eq hg (gskT_L hg hD2) (ginT_num hg 20)
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact ginT_eq hg (gskT_L hg hD4) (ginT_num hg 19)
  rcases List.mem_cons.mp hq with hq | hq
  · subst q
    exact gsa14FragValid_typed hg hn hm
      (gsa14FragProblem_typed hg (gsa14FragLeft_typed hg ha) (gsa14FragLeft_typed hg hb) (gskT_L hg hD1))
  rcases List.mem_cons.mp hq with hq | hq
  · subst q
    exact gsa14FragValid_typed hg hn hm
      (gsa14FragProblem_typed hg (gsa14FragRight_typed hg ha) (gsa14FragRight_typed hg hb) (gskT_L hg hD3))
  exact False.elim (List.not_mem_nil hq)

def gsa14FragMulAction (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14FragSoundAll g n)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b))
    (pV : gsa14BoolProof g (gsa14FragMul (gskAlgT g) (gsa14FragValidI g n m) a b dp)) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hAL := gsa14FragLeft_typed hg ha
  have hAR := gsa14FragRight_typed hg ha
  have hBL := gsa14FragLeft_typed hg hb
  have hBR := gsa14FragRight_typed hg hb
  have hD1 := gskT_L hg (gskT_R hg hdp)
  have hD2 := gskT_L hg (gskT_R hg (gskT_R hg (gskT_R hg hdp)))
  let guards := gsa14FragMulGuards g n m a b dp
  have hGuards := gsa14FragMulGuards_typed hg hn hm ha hb hdp
  let pBinA := gsa14FragAndsNth hg guards hGuards 0 pV
  let pBinB := gsa14FragAndsNth hg guards hGuards 1 pV
  let pL := gsa14FragAndsNth hg guards hGuards 5 pV
  let pR := gsa14FragAndsNth hg guards hGuards 6 pV
  let eR := gsa14NatImpApply hg (gsa14FragIHProblem hg hn hm hAR hBR hD2 hz hh) pR.typed
  let eL := gsa14NatImpApply hg (gsa14FragIHProblem hg hn hm hAL hBL hD1 eR.left hh) pL.typed
  let eSuffix := gsa14WordDecSecond hg hm hBL eR
  let eA := gsa14WordBinaryAction hg hm ha hz pA pBinA
  let eB := gsa14WordBinaryAction hg hm hb hz pB pBinB
  exact gsa14NatEqTrans hg eA
    (gsa14NatEqTrans hg (gsa14NatEqTrans hg eL eSuffix) (gsa14NatEqSymm hg eB))

end
end Gat
end TreeCalculus
