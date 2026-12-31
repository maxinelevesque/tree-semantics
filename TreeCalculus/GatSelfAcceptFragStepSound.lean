/-
# Actual common-guard successor step for numeric certificate soundness

The recognizer premise is transported beneath its actual truth lambda,
then unfolded by its checked successor equation. The two syntactic term
proofs and the finite rule proof are extracted internally. The actual
universal certificate IH is captured by source weakening.

* **`gsa14FragStepSound`**: from the actual universal internal IH, build
  the complete successor-fuel proof function for every original coded
  problem, fixed global syntax budget and suffix.

Not proved here. The closed certificate eliminator or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragRuleSound
import TreeCalculus.GatSelfAcceptFragRuleTyped

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n m x z h : Tm}

def gsa14FragStepGuards (g n m x : Tm) : List Tm :=
  let G := gskAlgT g
  let jp := G.r (G.l x)
  let a := gsa14FragEqLeft G x
  let b := gsa14FragEqRight G x
  [G.eq (G.l (G.l x)) (G.num 3), G.eq (G.l jp) (G.num (ginCodeCtx gsa14MonCtx2)),
    G.eq (gskT3 G jp) (G.num (ginCodeSrt Examples.Mon.M)),
    gsa14MonTOKI g m a, gsa14MonTOKI g m b,
    gsa14FragRule G (gsa14MonTOKI g m) (gsa14FragValidI g n m) a b (G.l (G.r x)) (G.r (G.r x))]

theorem gsa14FragStepGuards_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g))) :
    ∀ q, q ∈ gsa14FragStepGuards g n m x → GinT q (TmS g (ginBo g)) := by
  have hJ := gskT_L hg hx
  have hJP := gskT_R hg hJ
  have hA := gsa14FragEqLeft_typed hg hx
  have hB := gsa14FragEqRight_typed hg hx
  have hD := gskT_R hg hx
  intro q hq
  simp only [gsa14FragStepGuards] at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact ginT_eq hg (gskT_L hg hJ) (ginT_num hg 3)
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact ginT_eq hg (gskT_L hg hJP) (ginT_num hg (ginCodeCtx gsa14MonCtx2))
  rcases List.mem_cons.mp hq with hq | hq
  · subst q
    exact ginT_eq hg (gskT_R hg (gskT_R hg (gskT_R hg hJP))) (ginT_num hg (ginCodeSrt Examples.Mon.M))
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact gsa14MonTOK_typed hg hm hA
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact gsa14MonTOK_typed hg hm hB
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact gsa14FragRule_typed hg hn hm hA hB (gskT_L hg hD) (gskT_R hg hD)
  exact False.elim (List.not_mem_nil hq)

def gsa14FragStepSound (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14FragSoundAll g n))) :
    gsa14NatImp g (gsa14FragValidI g (giSucc g n) m x)
      (gsa14WordDecI g m (gsa14FragEqLeft (gskAlgT g) x) z)
      (gsa14WordDecI g m (gsa14FragEqRight (gskAlgT g) x) z) := by
  have hP := gsa14FragValid_typed hg (ginT_succ hg hn) hm hx
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have hmW := gseT_wkN hg hA hm
  have hxW := gseT_wkN hg hA hx
  have hzW := gseT_wkN hg hA hz
  have hIH := gseT_wkF gsa14FragSoundAll_fam hg hA hn hh
  have eN := ginSuccSub hE hg hn hp
  have eM := Derivable.refl hmW
  have eX := Derivable.refl hxW
  have eZ := Derivable.refl hzW
  have eP := gsa14FragValidSub hE hg hp (ginT_succ hg hn) hm hx eN eM eX
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eP))
  let A := gsa14Truth g (gsa14FragValidI g (giSucc g n) m x)
  let E := ext g A
  let nW := gseWkN g A n
  let mW := gseWkN g A m
  let xW := gseWkN g A x
  let guards := gsa14FragStepGuards E nW mW xW
  have hGuards := gsa14FragStepGuards_typed hE hnW hmW hxW
  let pValid : gsa14BoolProof E (gsa14FragValidI E (giSucc E nW) mW xW) :=
    ⟨gsa14FragValid_typed hE (ginT_succ hE hnW) hmW hxW, _, hInput⟩
  let pStep := gsa14BoolProofConvert hE pValid (gsa14FragAnds_typed hE guards hGuards)
    (gsa14FragValidSucc hE hnW hmW hxW)
  let pLeft := gsa14FragAndsNth hE guards hGuards 3 pStep
  let pRight := gsa14FragAndsNth hE guards hGuards 4 pStep
  let pRule := gsa14FragAndsNth hE guards hGuards 5 pStep
  have hL := gsa14FragEqLeft_typed hE hxW
  have hR := gsa14FragEqRight_typed hE hxW
  let wRule := gsa14FragRuleImp hE hnW hmW hL hR (gskT_L hE (gskT_R hE hxW))
    (gskT_R hE (gskT_R hE hxW)) hzW hIH pLeft pRight
  let w := gsa14NatImpApply hE wRule pRule.typed
  have hOL := gsa14WordDec_typed hg hm (gsa14FragEqLeft_typed hg hx) hz
  have hOR := gsa14WordDec_typed hg hm (gsa14FragEqRight_typed hg hx) hz
  have eL := gsa14WordDecSub hE hg hp hm (gsa14FragEqLeft_typed hg hx) hz eM
    (gsa14FragEqLeftSub hE hg hp hx eX) eZ
  have eR := gsa14WordDecSub hE hg hp hm (gsa14FragEqRight_typed hg hx) hz eM
    (gsa14FragEqRightSub hE hg hp hx eX) eZ
  exact gsa14NatImpIntro hg hP hOL hOR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hOL) (gslT_subN hE hg hp hOR) eL.symm eR.symm)

end
end Gat
end TreeCalculus
