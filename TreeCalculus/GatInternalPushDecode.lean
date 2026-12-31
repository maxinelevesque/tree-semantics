/-
# Internal parity/halving laws for original numeric operation constructors

One actual dependent natural recursor proves half(2n)=n. Actual parity
evidence then gives half(2n+1)=n, for an arbitrary INTERNAL number n.
The operation constructor consequently has the fixed model's symbol value,
even when its argument-list field is an arbitrary malformed numeric input.

Not proved here. Substitution recursion preserves this outer constructor,
arbitrary axiom lookup/classification, argument-list semantics, whole checker
successor, or a closed inhabitant of r15SoundUniformFalseTy.
-/
import TreeCalculus.GatInternalPushCongruence
import TreeCalculus.GatSelfKernelInt

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The generic negative guard eliminator underlying the original variable rule. -/
def gipNegativeRange {g b e : Tm} (hg : GinT g Con)
    (hb : GinT b (TmS g (ginBo g))) (he : GinT e (TmS g (ginBo g))) :
    { t : Tm // GinT t (TmS g (gseArr g
      (gsa14Truth g (gskIfB g b (ginFf g) e)) (giIdTy g (ginBo g) b (ginFf g)))) } := by
  have hB := ginT_bool hg
  have hFT : GinT (gseFT g) (Ty g) := ginT_id hg hB (ginT_false hg) (ginT_true hg)
  have hW := ginT_ext hg hFT
  have hp := ginT_p hg hFT
  have hTF := ginT_id hg hB (ginT_true hg) (ginT_false hg)
  have ht0 := gseT_lamA hg hFT hTF
    (ginConv hW (gseT_flip hW (gseT_qFT hg))
      ((gslS_idSubBF hW hg hp (ginT_true hg)).trans
        (ginCongId hW (ginT_bool hW) (gseTrueSub hW hg hp) (.refl (ginT_false hW)))).symm)
  have ht := ginConv hg ht0
    ((gseVarRAt hg he (ginT_true hg)).trans (gseCongArr hg (gseDomTrue hg he) (.refl hTF))).symm
  have hD := ginT_id hg hB (gskT_ifB hg (ginT_false hg) (ginT_false hg) he) (ginT_true hg)
  have hW' := ginT_ext hg hD
  have hp' := ginT_p hg hD
  have hFF := ginT_id hg hB (ginT_false hg) (ginT_false hg)
  have hf0 := gseT_lamA hg hD hFF
    (ginConv hW' (ginT_refl hW' (ginT_bool hW') (ginT_false hW'))
      ((gslS_idSubBF hW' hg hp' (ginT_false hg)).trans
        (ginCongId hW' (ginT_bool hW') (gslS_falseSub hW' hg hp') (.refl (ginT_false hW')))).symm)
  have hf := ginConv hg hf0 (gseVarRAt hg he (ginT_false hg)).symm
  exact ⟨Examples.TT.ifTm g (gseVarR g e) _ _ b,
    ginConv hg (ginT_if hg (gseT_varR hg he) ht hf hb) (gseVarRAt hg he hb)⟩

/-- Literal negative-guard evidence is consumed, rather than read in the host model. -/
def gipNotFalse {g b : Tm} (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g)))
    (p : gsa14BoolProof g (giNotI g b)) : gsa14BoolEq g b (ginFf g) := by
  have w := gipNegativeRange hg hb (ginT_true hg)
  exact ⟨hb, ginT_false hg, gseAplA g (gsa14Truth g (giNotI g b))
    (giIdTy g (ginBo g) b (ginFf g)) w.val p.term,
    gseT_aplA hg (gsa14Truth_typed hg p.guard)
      (ginT_id hg (ginT_bool hg) hb (ginT_false hg)) w.property p.typed⟩

def gipEvenParity {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    gsa14BoolEq g (ginOddI g (ginDblI g n)) (ginFf g) :=
  gipNotFalse hg (ginT_odd hg (ginT_dbl hg hn))
    (let w := gsa14BoolEqSymm hg
      ⟨ginT_true hg, ginT_not hg (ginT_odd hg (ginT_dbl hg hn)), _, gskVarRec_typed hg hn⟩
     ⟨w.left, w.term, w.typed⟩)

def gipOddParity {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    gsa14BoolEq g (ginOddI g (giSucc g (ginDblI g n))) (ginTt g) :=
  gsa14BoolEqSymm hg
    ⟨ginT_true hg, ginT_odd hg (ginT_succ hg (ginT_dbl hg hn)), _, ginOdRec_typed hg hn⟩

def gipSuccMap {g a b : Tm} (hg : GinT g Con) (w : gsa14NatEq g a b) :
    gsa14NatEq g (giSucc g a) (giSucc g b) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    (ginSuccSub hg hE hq (ginT_sgN hg hx)).trans (ginCongSucc hg (ginS_qN hg hx))
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (ginT_succ hE hq) w)
    (ginT_succ hg w.left) (ginT_succ hg w.right) (eAt w.left) (eAt w.right)

def gipHalfDblF (g n : Tm) : Tm := gseIdN g (gskHalfI g (ginDblI g n)) n

theorem gipHalfDblF_fam : GseFam gipHalfDblF where
  ty := fun hg hn => ginT_id hg (ginT_nat hg) (gskT_half hg (ginT_dbl hg hn)) hn
  sub := fun hg hd hs hn =>
    (gseIdN_fam.sub hg hd hs (gskT_half hd (ginT_dbl hd hn)) hn).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs (gskT_half hd (ginT_dbl hd hn)))
        (gslT_subN hg hd hs hn)
        (gsa14OHalf hg hd hs (ginT_dbl hd hn) (ginS_dblSub hg hd hs hn))
        (.refl (gslT_subN hg hd hs hn)))
  cong := fun hg hn en => gseIdN_fam.cong hg (gskT_half hg (ginT_dbl hg hn)) hn
    (gsa14HalfCong hg (ginT_dbl hg hn) (ginCongDbl hg hn en)) en

def gipHalfDblZero {g : Tm} (hg : GinT g Con) :
    gsa14NatEq g (gskHalfI g (ginDblI g (giZero g))) (giZero g) :=
  gsa14NatEqOf hg (gskT_half hg (ginT_dbl hg (ginT_zero hg))) (ginT_zero hg)
    ((gsa14HalfCong hg (ginT_dbl hg (ginT_zero hg)) (ginS_dblZero hg)).trans (gsa14HalfZero hg))

def gipHalfDblStep {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (w : gsa14NatEq g (gskHalfI g (ginDblI g n)) n) :
    gsa14NatEq g (gskHalfI g (ginDblI g (giSucc g n))) (giSucc g n) := by
  have hd := ginT_dbl hg hn
  have hsd := ginT_succ hg hd
  have hh := gskT_half hg hd
  have hhs := gskT_half hg hsd
  have e0 := (gsa14HalfCong hg (ginT_dbl hg (ginT_succ hg hn)) (ginS_dblSucc hg hn)).trans
    (gsa14HalfSucc hg hsd)
  have w0 := gsa14NatEqOf hg (gskT_half hg (ginT_dbl hg (ginT_succ hg hn)))
    (gskT_ifN hg (ginT_odd hg hsd) (ginT_succ hg hhs) hhs) e0
  have w1 := gsa14NatSelect hg (ginT_succ hg hhs) hhs true (gipOddParity hg hn)
  have w2 := gsa14NatEqTrans hg
    (gsa14NatEqOf hg hhs (gskT_ifN hg (ginT_odd hg hd) (ginT_succ hg hh) hh)
      (gsa14HalfSucc hg hd))
    (gsa14NatSelect hg (ginT_succ hg hh) hh false (gipEvenParity hg hn))
  exact gsa14NatEqTrans hg w0 (gsa14NatEqTrans hg w1
    (gipSuccMap hg (gsa14NatEqTrans hg w2 w)))

def gipHalfDblIndStep {g : Tm} (hg : GinT g Con) :
    { t : Tm // GinT t (TmS (gseE gipHalfDblF g)
      (gipHalfDblF (gseE gipHalfDblF g) (giSucc (gseE gipHalfDblF g) (gsePV gipHalfDblF g)))) } :=
  let hE := gseT_E gipHalfDblF_fam hg
  let hn := gseT_PV gipHalfDblF_fam hg
  let w := gipHalfDblStep hE hn
    ⟨gskT_half hE (ginT_dbl hE hn), hn, _, gseInd_hyp gipHalfDblF_fam hg⟩
  ⟨w.term, w.typed⟩

def gipHalfDblInd {g : Tm} (hg : GinT g Con) (n : Tm) : Tm :=
  giRec g (gseM gipHalfDblF g) (gipHalfDblZero hg).term (gipHalfDblIndStep hg).val n

theorem gipHalfDblInd_typed {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (gipHalfDblInd hg n) (TmS g (gipHalfDblF g n)) :=
  gseInd gipHalfDblF_fam hg (gipHalfDblZero hg).typed (gipHalfDblIndStep hg).property hn

def gipHalfOdd {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    gsa14NatEq g (gskHalfI g (giSucc g (ginDblI g n))) n :=
  gsa14NatEqTrans hg
    (gsa14NatEqOf hg (gskT_half hg (ginT_succ hg (ginT_dbl hg hn)))
      (gskT_ifN hg (ginT_odd hg (ginT_dbl hg hn))
        (ginT_succ hg (gskT_half hg (ginT_dbl hg hn))) (gskT_half hg (ginT_dbl hg hn)))
      (gsa14HalfSucc hg (ginT_dbl hg hn)))
    (gsa14NatEqTrans hg (gsa14NatSelect hg (ginT_succ hg (gskT_half hg (ginT_dbl hg hn)))
      (gskT_half hg (ginT_dbl hg hn)) false (gipEvenParity hg hn))
      ⟨gskT_half hg (ginT_dbl hg hn), hn, gipHalfDblInd hg n, gipHalfDblInd_typed hg hn⟩)

def gipHalfDblPf : Tm := Examples.TT.lamTm Examples.TT.emp (giNatTy Examples.TT.emp)
  (gipHalfDblF (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))
  (gipHalfDblInd (ginT_NE ginT_emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp)))

theorem gipHalfDblPf_typed : GinT gipHalfDblPf (TmS Examples.TT.emp
    (Examples.TT.piTy Examples.TT.emp (giNatTy Examples.TT.emp)
      (gipHalfDblF (giNE Examples.TT.emp) (qS Examples.TT.emp (giNatTy Examples.TT.emp))))) :=
  ginT_lam ginT_emp (ginT_nat ginT_emp) (gipHalfDblF_fam.ty (ginT_NE ginT_emp) (ginT_qN ginT_emp))
    (gipHalfDblInd_typed (ginT_NE ginT_emp) (ginT_qN ginT_emp))

/-- Constant-operation semantics for ANY internal argument field, with no image guard. -/
def gipValueOp {g f args : Tm} (hg : GinT g Con)
    (hf : GinT f (TmS g (giNatTy g))) (ha : GinT args (TmS g (giNatTy g))) :
    gsa14NatEq g (gipValue g (giSucc g (ginDblI g (gskPairI g f args)))) (gipSymbolValue g f) := by
  have hp := gskT_pair hg hf ha
  have ht := ginT_succ hg (ginT_dbl hg hp)
  have po := gipOddParity hg hp
  have eHead := gsa14NatEqTrans hg (gsa14NatEqL hg (gipHalfOdd hg hp)) (gsa14NatEqPairL hg hf ha)
  exact gsa14NatEqTrans hg (gipValueOdd hg ht ⟨po.left, po.term, po.typed⟩)
    (gipSymbolValueMap hg eHead)

end Gat
end TreeCalculus
