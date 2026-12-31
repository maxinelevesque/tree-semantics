/-
# The actual multiplication case of internal word-decoder stability

Both child codes are recognized syntactically. The internal induction
hypothesis is applied at the paired right child, then at the paired left
child with the new right suffix. Actual `J` congruence changes the remaining
suffix argument. No flattened-word equality is an input.

* **`gsa14WordStableMul`** constructs the actual proof function for the
  decoder's multiplication action from the actual universal internal IH.

Not proved here. The complete syntax-guarded stability step or numeric
fragment certificate soundness.
-/
import TreeCalculus.GatSelfAcceptWordStableBase
import TreeCalculus.GatSelfAcceptWordGuard

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n a b z h : Tm}

/-- The multiplication case uses the internal IH at every suffix it needs. -/
def gsa14WordStableMul (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (hh : GinT h (TmS g (gsa14WordStableAll g n))) :
    gsa14NatImp g (gskAnd (gskAlgT g) (gsa14MonTOKI g n a) (gsa14MonTOKI g n b))
      (gsa14WordMulAct g (gsa14WordFun g (giSucc g n)) a b z)
      (gsa14WordMulAct g (gsa14WordFun g n) a b z) := by
  let P := gskAnd (gskAlgT g) (gsa14MonTOKI g n a) (gsa14MonTOKI g n b)
  let A := gsa14Truth g P
  let E := ext g A
  let p := pS g A
  have hTA := gsa14MonTOK_typed hg hn ha
  have hTB := gsa14MonTOK_typed hg hn hb
  have hP := gskT_ifB hg hTA hTB (ginT_false hg)
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hzW := gseT_wkN hg hA hz
  have eN := Derivable.refl hnW
  have eA := Derivable.refl haW
  have eB := Derivable.refl hbW
  have eZ := Derivable.refl hzW
  have hAW := gsa14WordStableAll_fam.ty hE hnW
  have hIH := ginConv hE
    (ginT_tmSub hE hg (gsa14WordStableAll_fam.ty hg hn) hh hp)
    (gsa14WordStableAll_fam.sub hE hg hp hn)
  have eTA := gsa14MonTOKSub hE hg hp hn ha eN eA
  have eTB := gsa14MonTOKSub hE hg hp hn hb eN eB
  have hTAW := gsa14MonTOK_typed hE hnW haW
  have hTBW := gsa14MonTOK_typed hE hnW hbW
  have hPW := gskT_ifB hE hTAW hTBW (ginT_false hE)
  have eP := (gsa14And_sub hE hg hp hTA hTB).trans
    (gslCongIf hE eTB (.refl (ginT_false hE)) eTA (gslT_subB hE hg hp hTA))
  have hH := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE eP))
  let aW := gseWkN g A a
  let bW := gseWkN g A b
  let zW := gseWkN g A z
  let nW := gseWkN g A n
  let pA := gseAplA E (gsa14Truth E (gskAnd (gskAlgT E) (gsa14MonTOKI E nW aW) (gsa14MonTOKI E nW bW)))
    (gsa14Truth E (gsa14MonTOKI E nW aW)) (gsa14AndLeft E (gsa14MonTOKI E nW aW) (gsa14MonTOKI E nW bW)) (qS g A)
  let pB := gseAplA E (gsa14Truth E (gskAnd (gskAlgT E) (gsa14MonTOKI E nW aW) (gsa14MonTOKI E nW bW)))
    (gsa14Truth E (gsa14MonTOKI E nW bW)) (gsa14AndRight E (gsa14MonTOKI E nW aW) (gsa14MonTOKI E nW bW)) (qS g A)
  have hPA : GinT pA (TmS E (gsa14Truth E (gsa14MonTOKI E nW aW))) :=
    gseT_aplA hE (gsa14Truth_typed hE hPW) (gsa14Truth_typed hE hTAW)
      (gsa14AndLeft_typed hE hTAW hTBW) hH
  have hPB : GinT pB (TmS E (gsa14Truth E (gsa14MonTOKI E nW bW))) :=
    gseT_aplA hE (gsa14Truth_typed hE hPW) (gsa14Truth_typed hE hTBW)
      (gsa14AndRight_typed hE hTAW hTBW) hH
  have hpB := gskT_pair hE hbW hzW
  have eqR := gsa14NatImpApply hE (gsa14WordStableIH hE hnW hIH hpB)
    (gsa14MonPairTruth hE hnW hbW hzW ⟨hTBW, pB, hPB⟩).typed
  have hpA := gskT_pair hE haW eqR.left
  have eqL := gsa14NatImpApply hE (gsa14WordStableIH hE hnW hIH hpA)
    (gsa14MonPairTruth hE hnW haW eqR.left ⟨hTAW, pA, hPA⟩).typed
  have eqPair := gsa14NatEqPairSecond hE haW eqR
  have eqSuffix := gsa14NatEqAp hE (gsa14WordFun_typed hE hnW) eqPair
  have eqAct := gsa14NatEqTrans hE eqL eqSuffix
  have hFS := gsa14WordFun_typed hg (ginT_succ hg hn)
  have hF := gsa14WordFun_typed hg hn
  have hL := gsa14WordMulAct_typed hg hFS ha hb hz
  have hR := gsa14WordMulAct_typed hg hF ha hb hz
  have eFS := gsa14WordFunSub hE hg hp (ginT_succ hg hn) (ginSuccSub hE hg hn hp)
  have eF := gsa14WordFunSub hE hg hp hn eN
  have eL := gsa14WordMulActSub hE hg hp hFS ha hb hz eFS eA eB eZ
  have eR := gsa14WordMulActSub hE hg hp hF ha hb hz eF eA eB eZ
  exact gsa14NatImpIntro hg hP hL hR (gsa14NatEqConvert hE eqAct
    (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

end
end Gat
end TreeCalculus
