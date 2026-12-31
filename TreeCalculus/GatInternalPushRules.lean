/-
# Original numeric equation-rule soundness from the ACTUAL internal IH

Context, sort, endpoints and certificate fields below are arbitrary internal
numbers. Projection identities are propositional J proofs. The equation tag
is derived from the actual constructed original problem, then conjoined
internally with checker truth. Recursive premises apply the object-language
universal IH; no host Deriv recursion constructs these rule proofs.

The exported local rules use the exact original gskB6/7/8/9 expressions for
reflexivity, symmetry, transitivity and conversion. No extra syntax guard
or semantic equality assumption is added to their premises.

Not proved here. Operation/axiom branches, whole-dispatch classification,
successor assembly, the closed induction, or r15SoundUniformFalseTy. These
local rule functions need an actual IH in the ordinary induction-step sense;
there is no field assuming the completed invariant or its desired endpoint.
-/
import TreeCalculus.GatInternalPushInvariant
import TreeCalculus.GatSelfAcceptFragPair
import TreeCalculus.GatSelfAcceptWordImpLogic
import TreeCalculus.GatSelfAcceptWordAction

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gipProblem (g c a b s d : Tm) : Tm :=
  gskPairI g (gskJTmEq (gskAlgT g) c a b s) d

theorem gipProblem_typed {g c a b s d : Tm} (hg : GinT g Con)
    (hc : GinT c (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hs : GinT s (TmS g (giNatTy g)))
    (hd : GinT d (TmS g (giNatTy g))) : GinT (gipProblem g c a b s d) (TmS g (giNatTy g)) :=
  gskT_pair hg (gskT_pair hg (ginT_num hg 3) (gskT_pair hg hc (gskT_pair hg ha (gskT_pair hg hb hs)))) hd

section
variable {g c a b s d : Tm}

def gipProblemTag (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hs : GinT s (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gskLI g (gskLI g (gipProblem g c a b s d))) (giNum g 3) := by
  have htail := gskT_pair hg hc (gskT_pair hg ha (gskT_pair hg hb hs))
  have hj := gskT_pair hg (ginT_num hg 3) htail
  exact gsa14NatEqTrans hg (gsa14NatEqL hg (gsa14NatEqPairL hg hj hd))
    (gsa14NatEqPairL hg (ginT_num hg 3) htail)

def gipProblemTail (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hs : GinT s (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gskRI g (gskRI g (gskLI g (gipProblem g c a b s d))))
      (gskPairI g a (gskPairI g b s)) := by
  have habs := gskT_pair hg ha (gskT_pair hg hb hs)
  have htail := gskT_pair hg hc habs
  have hj := gskT_pair hg (ginT_num hg 3) htail
  let e0 := gsa14NatEqPairL hg hj hd
  let e1 := gsa14NatEqTrans hg (gsa14NatEqR hg e0) (gsa14NatEqPairR hg (ginT_num hg 3) htail)
  exact gsa14NatEqTrans hg (gsa14NatEqR hg e1) (gsa14NatEqPairR hg hc habs)

def gipProblemLeft (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hs : GinT s (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14FragEqLeft (gskAlgT g) (gipProblem g c a b s d)) a :=
  gsa14NatEqTrans hg (gsa14NatEqL hg (gipProblemTail hg hc ha hb hs hd))
    (gsa14NatEqPairL hg ha (gskT_pair hg hb hs))

def gipProblemRight (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hs : GinT s (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14FragEqRight (gskAlgT g) (gipProblem g c a b s d)) b :=
  gsa14NatEqTrans hg
    (gsa14NatEqL hg (gsa14NatEqTrans hg (gsa14NatEqR hg (gipProblemTail hg hc ha hb hs hd))
      (gsa14NatEqPairR hg ha (gskT_pair hg hb hs))))
    (gsa14NatEqPairL hg hb hs)

end

/-- An already constructed truth proof can be conjoined by a literal lambda. -/
def gipConjoinKnown {g p q : Tm} (hg : GinT g Con) (pTrue : gsa14BoolProof g p)
    (hq : GinT q (TmS g (ginBo g))) : gsa14MonoWitness g q (gskAnd (gskAlgT g) p q) := by
  have hA := gsa14Truth_typed hg hq
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hpW := gslT_subB hE hg hp pTrue.guard
  have hqW := gslT_subB hE hg hp hq
  let pW : gsa14BoolProof (ext g (gsa14Truth g q)) (gsa14SB _ g (pS g (gsa14Truth g q)) p) :=
    ⟨hpW, tmSub _ g (gsa14Truth g p) pTrue.term (pS g (gsa14Truth g q)),
      ginConv hE (ginT_tmSub hE hg (gsa14Truth_typed hg pTrue.guard) pTrue.typed hp)
        (gsa14Truth_sub hE hg hp pTrue.guard)⟩
  let qW : gsa14BoolProof (ext g (gsa14Truth g q)) (gsa14SB _ g (pS g (gsa14Truth g q)) q) :=
    ⟨hqW, qS g (gsa14Truth g q), ginConv hE (ginT_q hg hA) (gsa14Truth_sub hE hg hp hq)⟩
  let both := gsa14BoolAndProof hE pW qW
  have hTarget := gskT_ifB hg pTrue.guard hq (ginT_false hg)
  have ec := (gsa14Truth_sub hE hg hp hTarget).trans
    (gsa14Truth_cong hE (gsa14And_sub hE hg hp pTrue.guard hq))
  exact ⟨hq, hTarget,
    gseLamA g (gsa14Truth g q) (gsa14Truth g (gskAnd (gskAlgT g) p q)) both.term,
    gseT_lamA hg hA (gsa14Truth_typed hg hTarget) (ginConv hE both.typed ec.symm)⟩

/-- A computed original equation has tag3 by propositional pair projection. -/
def gipProblemTagTrue {g c a b s d : Tm} (hg : GinT g Con)
    (hc : GinT c (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hs : GinT s (TmS g (giNatTy g)))
    (hd : GinT d (TmS g (giNatTy g))) :
    gsa14BoolProof g (ginEqI g (gskLI g (gskLI g (gipProblem g c a b s d))) (giNum g 3)) := by
  let w := gsa14NatEqTest hg (gsa14NatEqSymm hg (gipProblemTag hg hc ha hb hs hd)) 3
  let r : gsa14BoolProof g (ginEqI g (giNum g 3) (giNum g 3)) :=
    ⟨ginT_eq hg (ginT_num hg 3) (ginT_num hg 3), giRefl g (ginBo g) (ginTt g),
      ginConv hg (ginT_refl hg (ginT_bool hg) (ginT_true hg))
        (gsa14Truth_cong hg (gsa14EqNum hg 3 3)).symm⟩
  exact gsa14BoolTruthAlong hg w r

/-- Apply the actual universal IH at arbitrary ORIGINAL numeric equation data.
The redundant tag guard is discharged internally, leaving only original checker truth. -/
def gipIHProblem {g n c a b s d h : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hc : GinT c (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hs : GinT s (TmS g (giNatTy g))) (hd : GinT d (TmS g (giNatTy g)))
    (hh : GinT h (TmS g (gipInvariantAll g n))) :
    gsa14NatImp g
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP))) (gipProblem g c a b s d))
      (gipValue g a) (gipValue g b) := by
  have hx := gipProblem_typed hg hc ha hb hs hd
  have hc' := gskT_apB hg (gskT_chk hg hn (ginT_num hg (gskCodePres r15SoundExampleP))) hx
  let w := gsa14NatImpEndpoints hg (gipInvariantIH hg hn hx hh)
    (gipValueMap hg (gipProblemLeft hg hc ha hb hs hd))
    (gipValueMap hg (gipProblemRight hg hc ha hb hs hd))
  exact gsa14NatImpPre hg (gipConjoinKnown hg (gipProblemTagTrue hg hc ha hb hs hd) hc') w

section
variable {g n jt jp dp h : Tm}

/-- Exact original reflexivity branch; its term-typing check is safely discarded. -/
def gipRule6 (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hjt : GinT jt (TmS g (giNatTy g))) (hjp : GinT jp (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) :
    gsa14NatImp g (gskB6 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp)
      (gipValue g (gskF2 (gskAlgT g) jp)) (gipValue g (gskF3 (gskAlgT g) jp)) := by
  let w := gipCodeEqGuard hg (gskT_L hg (gskT_R hg hjp)) (gskT_L hg (gskT_R hg (gskT_R hg hjp)))
  have hr := gskT_apB hg (gskT_chk hg hn (ginT_num hg (gskCodePres r15SoundExampleP)))
    (gskT_pair hg (gskT_pair hg (ginT_num hg 2)
      (gskT_pair hg (gskT_L hg hjp) (gskT_pair hg (gskT_L hg (gskT_R hg hjp))
        (gskT_R hg (gskT_R hg (gskT_R hg hjp)))))) hdp)
  let inner : gsa14MonoWitness g (gskAnd (gskAlgT g) (ginEqI g (gskF2 (gskAlgT g) jp)
      (gskF3 (gskAlgT g) jp)) _) (ginEqI g (gskF2 (gskAlgT g) jp) (gskF3 (gskAlgT g) jp)) :=
    ⟨gskT_ifB hg w.guard hr (ginT_false hg), w.guard, _, gsa14AndLeft_typed hg w.guard hr⟩
  let outer : gsa14MonoWitness g (gskB6 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp) _ :=
    ⟨gskT_ifB hg (ginT_eq hg hjt (ginT_num hg 3)) inner.left (ginT_false hg), inner.left,
      _, gsa14AndRight_typed hg (ginT_eq hg hjt (ginT_num hg 3)) inner.left⟩
  exact gsa14NatImpPre hg outer (gsa14NatImpPre hg inner w)

/-- Exact original symmetry branch, applying the object-language IH to its premise. -/
def gipRule7 (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hjt : GinT jt (TmS g (giNatTy g))) (hjp : GinT jp (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) (hh : GinT h (TmS g (gipInvariantAll g n))) :
    gsa14NatImp g (gskB7 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp)
      (gipValue g (gskF2 (gskAlgT g) jp)) (gipValue g (gskF3 (gskAlgT g) jp)) := by
  let w := gsa14NatImpSymm hg (gipIHProblem hg hn (gskT_L hg hjp)
    (gskT_L hg (gskT_R hg (gskT_R hg hjp))) (gskT_L hg (gskT_R hg hjp))
    (gskT_R hg (gskT_R hg (gskT_R hg hjp))) hdp hh)
  exact gsa14NatImpPre hg
    ⟨gskT_ifB hg (ginT_eq hg hjt (ginT_num hg 3)) w.guard (ginT_false hg), w.guard,
      _, gsa14AndRight_typed hg (ginT_eq hg hjt (ginT_num hg 3)) w.guard⟩ w

/-- Exact original transitivity branch; BOTH recursive proofs are actual IH applications. -/
def gipRule8 (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hjt : GinT jt (TmS g (giNatTy g))) (hjp : GinT jp (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) (hh : GinT h (TmS g (gipInvariantAll g n))) :
    gsa14NatImp g (gskB8 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp)
      (gipValue g (gskF2 (gskAlgT g) jp)) (gipValue g (gskF3 (gskAlgT g) jp)) := by
  have hc := gskT_L hg hjp
  have ha := gskT_L hg (gskT_R hg hjp)
  have hb := gskT_L hg (gskT_R hg (gskT_R hg hjp))
  have hs := gskT_R hg (gskT_R hg (gskT_R hg hjp))
  let w1 := gipIHProblem hg hn hc ha (gskT_L hg hdp) hs (gskT_L hg (gskT_R hg hdp)) hh
  let w2 := gipIHProblem hg hn hc (gskT_L hg hdp) hb hs (gskT_R hg (gskT_R hg hdp)) hh
  let w := gsa14NatImpAndTrans hg w1 w2
  exact gsa14NatImpPre hg
    ⟨gskT_ifB hg (ginT_eq hg hjt (ginT_num hg 3)) w.guard (ginT_false hg), w.guard,
      _, gsa14AndRight_typed hg (ginT_eq hg hjt (ginT_num hg 3)) w.guard⟩ w

/-- Exact original conversion branch. Sort erasure changes no interpreted endpoint. -/
def gipRule9 (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hjt : GinT jt (TmS g (giNatTy g))) (hjp : GinT jp (TmS g (giNatTy g)))
    (hdp : GinT dp (TmS g (giNatTy g))) (hh : GinT h (TmS g (gipInvariantAll g n))) :
    gsa14NatImp g (gskB9 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp)
      (gipValue g (gskF2 (gskAlgT g) jp)) (gipValue g (gskF3 (gskAlgT g) jp)) := by
  have hc := gskT_L hg hjp
  have ha := gskT_L hg (gskT_R hg hjp)
  have hb := gskT_L hg (gskT_R hg (gskT_R hg hjp))
  have hs := gskT_R hg (gskT_R hg (gskT_R hg hjp))
  have hsrc := gskT_L hg hdp
  let w := gipIHProblem hg hn hc ha hb hsrc (gskT_L hg (gskT_R hg hdp)) hh
  have hSort := gskT_apB hg (gskT_chk hg hn (ginT_num hg (gskCodePres r15SoundExampleP)))
    (gskT_pair hg (gskT_pair hg (ginT_num hg 4) (gskT_pair hg hc (gskT_pair hg hsrc hs)))
      (gskT_R hg (gskT_R hg hdp)))
  let inner : gsa14MonoWitness g (gskAnd (gskAlgT g) _ _) _ :=
    ⟨gskT_ifB hg w.guard hSort (ginT_false hg), w.guard, _, gsa14AndLeft_typed hg w.guard hSort⟩
  let outer : gsa14MonoWitness g (gskB9 (gskAlgT g)
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp) _ :=
    ⟨gskT_ifB hg (ginT_eq hg hjt (ginT_num hg 3)) inner.left (ginT_false hg), inner.left,
      _, gsa14AndRight_typed hg (ginT_eq hg hjt (ginT_num hg 3)) inner.left⟩
  exact gsa14NatImpPre hg outer (gsa14NatImpPre hg inner w)

end
end Gat
end TreeCalculus
