/-
# An original-code semantic invariant for the second ground presentation

The interpretation is total on ALL numeric term codes. It agrees with the
actual round15 model: variables denote their indices, symbol two denotes
one, and every other operation denotes zero, independently of its arguments.
This special algebra needs no syntax-evaluation fuel. Checker fuel remains
an independent, arbitrary internal number. No syntax-recognition guard is
added to checker acceptance; the judgement-tag test only selects equations.

The motive is natural under arbitrary internal substitutions. Its universal
IH is an actual object-language function, applied to an arbitrary recursive
problem. The zero-fuel proof is constructed internally. Code equality,
symmetry and transitivity act on literal identity evidence.

Not proved here. The successor step (especially arbitrary numeric axiom
lookup/substitution and operation classification), the closed induction or
an inhabitant of r15SoundUniformFalseTy. There is no supplied soundness field.
This is a fixed constant-operation algebra, not a universal model evaluator,
an arbitrary-arity argument interpreter, or a dependent-carrier model.
-/
import TreeCalculus.GatInternalSound15Residual
import TreeCalculus.GatSelfAcceptFragSoundFam
import TreeCalculus.GatSelfAcceptWordImpCalc

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- A total original-code interpreter, including malformed numeric inputs. -/
def gipValue (g t : Tm) : Tm :=
  gskIfN g (ginOddI g t)
    (gskIfN g (ginEqI g (gskLI g (gskHalfI g t)) (giNum g 2)) (giNum g 1) (giNum g 0))
    (gskHalfI g t)

def gipValueN (t : Nat) : Nat :=
  cond (decide (t % 2 = 1)) (cond (decide ((ginUnpair (t / 2)).1 = 2)) 1 0) (t / 2)

theorem gipValue_typed {g t : Tm} (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gipValue g t) (TmS g (giNatTy g)) :=
  gskT_ifN hg (ginT_odd hg ht)
    (gskT_ifN hg (ginT_eq hg (gskT_L hg (gskT_half hg ht)) (ginT_num hg 2))
      (ginT_num hg 1) (ginT_num hg 0)) (gskT_half hg ht)

/-- Source substitution commutes with the numeric interpretation, at OPEN inputs. -/
theorem gipValue_sub {g d s t u : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (ht : GinT t (TmS d (giNatTy d)))
    (et : GinE (gsa14SN g d s t) u (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gipValue d t)) (gipValue g u) (TmS g (giNatTy g)) := by
  have hh := gskT_half hd ht
  have hl := gskT_L hd hh
  have he := ginT_eq hd hl (ginT_num hd 2)
  have ehalf := gsa14OHalf hg hd hs ht et
  have eleft := gsa14OL hg hd hs hh ehalf
  have ee := gsa14OEq hg hd hs hl (ginT_num hd 2) eleft (ginNumSub hg hd hs 2)
  exact gsa14OIfN hg hd hs (gskT_ifN hd he (ginT_num hd 1) (ginT_num hd 0)) hh
    (ginT_odd hd ht)
    (gsa14OIfN hg hd hs (ginT_num hd 1) (ginT_num hd 0) he
      (ginNumSub hg hd hs 1) (ginNumSub hg hd hs 0) ee)
    ehalf (gsa14OOdd hg hd hs ht et)

theorem gipValue_cong {g t u : Tm} (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g)))
    (e : GinE t u (TmS g (giNatTy g))) :
    GinE (gipValue g t) (gipValue g u) (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gipValue_typed hg ht)).symm.trans
    (gipValue_sub hg hg (gsa14IdSub_typed hg) ht ((gsa14TmId hg (ginT_nat hg) ht).trans e))

/-- Actual computation for arbitrary numeral-valued inputs, without a grammar premise. -/
theorem gipValue_compute {g d s t : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (ht : GinT t (TmS d (giNatTy d))) (n : Nat)
    (et : GinE (gsa14SN g d s t) (giNum g n) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gipValue d t)) (giNum g (gipValueN n)) (TmS g (giNatTy g)) := by
  have hh := gskT_half hd ht
  have hl := gskT_L hd hh
  have he := ginT_eq hd hl (ginT_num hd 2)
  have ehalf := gsa14CHalf hg hd hs ht et
  have eleft := gsa14CL hg hd hs hh ehalf
  have ee := gsa14CEq hg hd hs hl (ginT_num hd 2) eleft (ginNumSub hg hd hs 2)
  exact gsa14CIfN hg hd hs (gskT_ifN hd he (ginT_num hd 1) (ginT_num hd 0)) hh
    (ginT_odd hd ht) _
    (gsa14CIfN hg hd hs (ginT_num hd 1) (ginT_num hd 0) he _
      (ginNumSub hg hd hs 1) (ginNumSub hg hd hs 0) ee)
    ehalf (gsa14COdd hg hd hs ht et)

theorem gipValue_num {g : Tm} (hg : GinT g Con) (n : Nat) :
    GinE (gipValue g (giNum g n)) (giNum g (gipValueN n)) (TmS g (giNatTy g)) :=
  (gsa14TmId hg (ginT_nat hg) (gipValue_typed hg (ginT_num hg n))).symm.trans
    (gipValue_compute hg hg (gsa14IdSub_typed hg) (ginT_num hg n) n
      (gsa14TmId hg (ginT_nat hg) (ginT_num hg n)))

/-- The total value definition agrees with the syntactic interpretation on codes. -/
theorem gipValueN_code (t : Tm) : gipValueN (ginCodeTm t) =
    match t with
    | .var i => i
    | .op f _ => if f = 2 then 1 else 0 := by
  cases t with
  | var i => simp [gipValueN, ginCodeTm]
  | op f ts => simp [gipValueN, ginCodeTm, ginUnpair_pair]

/-- The actual finite model, at every symbol, is this constant-operation algebra. -/
theorem gipModel_app {g x : Tm} (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (f : Nat) :
    GinE (gskApN g (r15SoundExampleModel g false f) x)
      (giNum g (if f = 2 then 1 else 0)) (TmS g (giNatTy g)) := by
  cases f with
  | zero => exact r15SoundConst_app hg hx 0
  | succ f => cases f with
    | zero => exact r15SoundConst_app hg hx 0
    | succ f => cases f with
      | zero => exact r15SoundConst_app hg hx 1
      | succ f => cases f with
        | zero => exact r15SoundConst_app hg hx 0
        | succ f => exact r15SoundConst_app hg hx 0

/-- This is the SAME interpretation used by the accepted relative-soundness schema. -/
theorem gipValue_code {g : Tm} (hg : GinT g Con) (t : Tm) :
    GinE (gipValue g (giNum g (ginCodeTm t)))
      (r15SoundEval g (r15SoundExampleModel g false) (r15SoundExampleEnv g) t)
      (TmS g (giNatTy g)) := by
  have e := gipValue_num hg (ginCodeTm t)
  rw [gipValueN_code] at e
  cases t with
  | var i => exact e
  | op f ts => exact e.trans (gipModel_app hg
      (r15SoundEvalL_typed hg _ _ (r15SoundExampleModel_typed hg false) (fun i => ginT_num hg i) ts) f).symm

/-- A total original-checker guard: only the ORIGINAL judgement-tag is tested. -/
def gipAcceptedEq (g n x : Tm) : Tm :=
  gskAnd (gskAlgT g) (ginEqI g (gskLI g (gskLI g x)) (giNum g 3))
    (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP))) x)

theorem gipAcceptedEq_typed {g n x : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g))) :
    GinT (gipAcceptedEq g n x) (TmS g (ginBo g)) :=
  gskT_ifB hg (ginT_eq hg (gskT_L hg (gskT_L hg hx)) (ginT_num hg 3))
    (gskT_apB hg (gskT_chk hg hn (ginT_num hg _)) hx) (ginT_false hg)

theorem gipAcceptedEq_sub {g d s n x n' x' : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (hn : GinT n (TmS d (giNatTy d))) (hx : GinT x (TmS d (giNatTy d)))
    (en : GinE (gsa14SN g d s n) n' (TmS g (giNatTy g)))
    (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gipAcceptedEq d n x)) (gipAcceptedEq g n' x') (TmS g (ginBo g)) := by
  have ht := ginT_eq hd (gskT_L hd (gskT_L hd hx)) (ginT_num hd 3)
  have hc := gskT_apB hd (gskT_chk hd hn (ginT_num hd (gskCodePres r15SoundExampleP))) hx
  have eTag := gsa14OEq hg hd hs (gskT_L hd (gskT_L hd hx)) (ginT_num hd 3)
    (gsa14OL hg hd hs (gskT_L hd hx) (gsa14OL hg hd hs hx ex)) (ginNumSub hg hd hs 3)
  have eChk := gsa14OpenChkAp hg hd hs hn (ginT_num hd (gskCodePres r15SoundExampleP)) hx
    en (ginNumSub hg hd hs _) ex
  exact (gsa14And_sub hg hd hs ht hc).trans
    (gslCongIf hg eChk (.refl (ginT_false hg)) eTag (gslT_subB hg hd hs ht))

theorem gipAcceptedEq_cong {g n x n' x' : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hx : GinT x (TmS g (giNatTy g)))
    (en : GinE n n' (TmS g (giNatTy g))) (ex : GinE x x' (TmS g (giNatTy g))) :
    GinE (gipAcceptedEq g n x) (gipAcceptedEq g n' x') (TmS g (ginBo g)) :=
  (gsa14TmId hg (ginT_bool hg) (gipAcceptedEq_typed hg hn hx)).symm.trans
    (gipAcceptedEq_sub hg hg (gsa14IdSub_typed hg) hn hx
      ((gsa14TmId hg (ginT_nat hg) hn).trans en) ((gsa14TmId hg (ginT_nat hg) hx).trans ex))

/-- Stronger than the fixed false endpoint: all original numeric equation problems. -/
def gipInvariantF (g n x : Tm) : Tm :=
  gsa14NatImpF g (gipAcceptedEq g n x)
    (gipValue g (gsa14FragEqLeft (gskAlgT g) x))
    (gipValue g (gsa14FragEqRight (gskAlgT g) x))

theorem gipInvariantF_fam : GseFam2 gipInvariantF where
  ty := fun hg hn hx => gsa14NatImpF_typed hg (gipAcceptedEq_typed hg hn hx)
    (gipValue_typed hg (gsa14FragEqLeft_typed hg hx)) (gipValue_typed hg (gsa14FragEqRight_typed hg hx))
  sub := fun hg hd hs hn hx =>
    (gsa14NatImpF_sub hg hd hs (gipAcceptedEq_typed hd hn hx)
      (gipValue_typed hd (gsa14FragEqLeft_typed hd hx)) (gipValue_typed hd (gsa14FragEqRight_typed hd hx))).trans
      (gsa14NatImpF_cong hg
        (gipAcceptedEq_sub hg hd hs hn hx (.refl (gslT_subN hg hd hs hn)) (.refl (gslT_subN hg hd hs hx)))
        (gipValue_sub hg hd hs (gsa14FragEqLeft_typed hd hx)
          (gsa14FragEqLeftSub hg hd hs hx (.refl (gslT_subN hg hd hs hx))))
        (gipValue_sub hg hd hs (gsa14FragEqRight_typed hd hx)
          (gsa14FragEqRightSub hg hd hs hx (.refl (gslT_subN hg hd hs hx)))))
  cong := fun hg hn hx en ex => gsa14NatImpF_cong hg
    (gipAcceptedEq_cong hg hn hx en ex)
    (gipValue_cong hg (gsa14FragEqLeft_typed hg hx) (gsa14FragEqLeftCong hg hx ex))
    (gipValue_cong hg (gsa14FragEqRight_typed hg hx) (gsa14FragEqRightCong hg hx ex))

def gipInvariantAll (g n : Tm) : Tm := gsePi gipInvariantF g n
theorem gipInvariantAll_fam : GseFam gipInvariantAll := gsePi_fam gipInvariantF_fam

/-- Recursive premises must use this internal application, not host Deriv recursion. -/
def gipInvariantIH {g n x h : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hx : GinT x (TmS g (giNatTy g))) (hh : GinT h (TmS g (gipInvariantAll g n))) :
    gsa14NatImp g (gipAcceptedEq g n x)
      (gipValue g (gsa14FragEqLeft (gskAlgT g) x))
      (gipValue g (gsa14FragEqRight (gskAlgT g) x)) :=
  ⟨gipAcceptedEq_typed hg hn hx, gipValue_typed hg (gsa14FragEqLeft_typed hg hx),
    gipValue_typed hg (gsa14FragEqRight_typed hg hx), gseApl gipInvariantF g n h x,
    gseApPi gipInvariantF_fam hg hn hh hx⟩

/-- The interpretation maps propositional code identities using an actual J term. -/
def gipValueMap {g a b : Tm} (hg : GinT g Con) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gipValue g a) (gipValue g b) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gipValue_sub hg hE (ginT_sgN hg hx) hq (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (gipValue_typed hE hq) w)
    (gipValue_typed hg w.left) (gipValue_typed hg w.right) (eAt w.left) (eAt w.right)

/-- The reflexivity rule's numeric equality test is CONSUMED as identity evidence. -/
def gipCodeEqGuard {g a b : Tm} (hg : GinT g Con)
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g))) :
    gsa14NatImp g (ginEqI g a b) (gipValue g a) (gipValue g b) := by
  have hP := ginT_eq hg ha hb
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have haW := gseT_wkN hg hA ha
  have hbW := gseT_wkN hg hA hb
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hp hP).trans (gsa14Truth_cong hE (gslEqSub hE hg hp ha hb)))
  let w := gipValueMap hE (gsa14NatEqReflect hE haW hbW hInput)
  have hL := gipValue_typed hg ha
  have hR := gipValue_typed hg hb
  have eL := gipValue_sub hE hg hp ha (.refl haW)
  have eR := gipValue_sub hE hg hp hb (.refl hbW)
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hp hL) (gslT_subN hE hg hp hR) eL.symm eR.symm)

/-- Zero fuel soundness is a literal proof function for every numeric problem. -/
def gipInvariantZero {g x : Tm} (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    gsa14NatImp g (gipAcceptedEq g (giZero g) x)
      (gipValue g (gsa14FragEqLeft (gskAlgT g) x))
      (gipValue g (gsa14FragEqRight (gskAlgT g) x)) := by
  have hTag := ginT_eq hg (gskT_L hg (gskT_L hg hx)) (ginT_num hg 3)
  have hC := gskT_apB hg (gskT_chk hg (ginT_zero hg) (ginT_num hg (gskCodePres r15SoundExampleP))) hx
  have hL := gipValue_typed hg (gsa14FragEqLeft_typed hg hx)
  have hR := gipValue_typed hg (gsa14FragEqRight_typed hg hx)
  let m : gsa14MonoWitness g (gipAcceptedEq g (giZero g) x)
      (gskApB g (gskChkI g (giZero g) (giNum g (gskCodePres r15SoundExampleP))) x) :=
    ⟨gipAcceptedEq_typed hg (ginT_zero hg) hx, hC, _, gsa14AndRight_typed hg hTag hC⟩
  let w := gsa14NatImpConvert hg (gsa14NatImpFalse hg hL hR) hC hL hR
    (gsk2_chkZeroAp hg (ginT_num hg _) hx).symm (.refl hL) (.refl hR)
  exact gsa14NatImpPre hg m w

/-- Actual lambda over an arbitrary numeric problem; base for dependent fuel induction. -/
def gipInvariantBase {g : Tm} (hg : GinT g Con) :
    {t : Tm // GinT t (TmS g (gipInvariantAll g (giZero g)))} := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have ez := ginZeroSub hE hg (ginT_p hg (ginT_nat hg))
  have ec := gipInvariantF_fam.cong hE
    (gslT_subN hE hg (ginT_p hg (ginT_nat hg)) (ginT_zero hg)) hq ez (.refl hq)
  exact ⟨Examples.TT.lamTm g (giNatTy g)
    (gipInvariantF (giNE g) (gseWN g (giZero g)) (qS g (giNatTy g)))
    (gipInvariantZero hE hq).term,
    ginT_lam hg (ginT_nat hg) (gipInvariantF_fam.ty hE (gseT_WN hg (ginT_zero hg)) hq)
      (ginConv hE (gipInvariantZero hE hq).typed ec.symm)⟩

end Gat
end TreeCalculus
