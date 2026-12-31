/-
# Original numeric operation congruence for the fixed interpretation

Every operation of the benchmark algebra is constant in its arguments.
Consequently the original branch's two parity tests and operation-index
equality already suffice for semantic congruence. All other ORIGINAL checks
remain in the premise and are consumed/discarded by internal conjunction
elimination. No term-code image restriction or semantic guard is added.

Not proved here. Numeric axiom lookup/substitution classification, finite
nonconstant operation models, argument-list semantics, whole successor
assembly, or a closed inhabitant of r15SoundUniformFalseTy.
-/
import TreeCalculus.GatInternalPushRules

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gipSymbolValue (g f : Tm) : Tm :=
  gskIfN g (ginEqI g f (giNum g 2)) (giNum g 1) (giNum g 0)

theorem gipSymbolValue_typed {g f : Tm} (hg : GinT g Con) (hf : GinT f (TmS g (giNatTy g))) :
    GinT (gipSymbolValue g f) (TmS g (giNatTy g)) :=
  gskT_ifN hg (ginT_eq hg hf (ginT_num hg 2)) (ginT_num hg 1) (ginT_num hg 0)

theorem gipSymbolValue_sub {g d s f f' : Tm} (hg : GinT g Con) (hd : GinT d Con)
    (hs : GinT s (Sub g d)) (hf : GinT f (TmS d (giNatTy d)))
    (ef : GinE (gsa14SN g d s f) f' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gipSymbolValue d f)) (gipSymbolValue g f') (TmS g (giNatTy g)) :=
  gsa14OIfN hg hd hs (ginT_num hd 1) (ginT_num hd 0) (ginT_eq hd hf (ginT_num hd 2))
    (ginNumSub hg hd hs 1) (ginNumSub hg hd hs 0)
    (gsa14OEq hg hd hs hf (ginT_num hd 2) ef (ginNumSub hg hd hs 2))

def gipSymbolValueMap {g a b : Tm} (hg : GinT g Con) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gipSymbolValue g a) (gipSymbolValue g b) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gipSymbolValue_sub hg hE (ginT_sgN hg hx) hq (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg (gipSymbolValue_typed hE hq) w)
    (gipSymbolValue_typed hg w.left) (gipSymbolValue_typed hg w.right) (eAt w.left) (eAt w.right)

def gipValueOdd {g a : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (ginOddI g a)) :
    gsa14NatEq g (gipValue g a) (gipSymbolValue g (gskLI g (gskHalfI g a))) :=
  gsa14NatSelect hg (gipSymbolValue_typed hg (gskT_L hg (gskT_half hg ha))) (gskT_half hg ha)
    true ⟨p.guard, ginT_true hg, p.term, p.typed⟩

/-- Semantic congruence on arbitrary numeric codes, from actual original syntax tests. -/
def gipHeadCongruence {g a b : Tm} (hg : GinT g Con)
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (pa : gsa14BoolProof g (ginOddI g a)) (pb : gsa14BoolProof g (ginOddI g b))
    (pf : gsa14BoolProof g (ginEqI g (gskLI g (gskHalfI g a)) (gskLI g (gskHalfI g b)))) :
    gsa14NatEq g (gipValue g a) (gipValue g b) :=
  gsa14NatEqTrans hg (gipValueOdd hg ha pa)
    (gsa14NatEqTrans hg
      (gipSymbolValueMap hg (gsa14NatEqReflect hg (gskT_L hg (gskT_half hg ha))
        (gskT_L hg (gskT_half hg hb)) pf.typed))
      (gsa14NatEqSymm hg (gipValueOdd hg hb pb)))

/-- The remaining checks of ORIGINAL gskB10, after its operation-head tests. -/
def gipB10Rest (G : GskAlg) (p : G.N) (r : G.N → G.B) (jp dp : G.N) : G.B :=
  gskNand G (G.isZ (G.drop p (G.l (G.half (gskF2 G jp)))))
    (gskAnd G (G.eq (G.l (G.nth p (G.l (G.half (gskF2 G jp))))) (G.num 1))
      (gskAnd G (G.eq (G.subS (G.r (G.half (gskF2 G jp)))
        (G.r (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) (gskT3 G jp))
        (r (G.pair (gskJArgsEq G (G.l jp) (G.r (G.half (gskF2 G jp)))
          (G.r (G.half (gskF2 G jp))) (G.r (G.half (gskF3 G jp)))
          (G.l (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) dp))))

theorem gipB10Rest_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {p jp dp : G.N} {r : G.N → G.B} {fp fjp fdp : X → C.N} {fr : X → C.N → C.B}
    (hp : R.RN p fp) (hjp : R.RN jp fjp) (hdp : R.RN dp fdp)
    (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun x => fr x (fa x))) :
    R.RB (gipB10Rest G p r jp dp) (fun x => gipB10Rest C (fp x) (fr x) (fjp x) (fdp x)) := by
  simp only [gipB10Rest, gskAnd, gskNand, gskF2, gskT2, gskF3, gskT3, gskJArgsEq]
  repeat' (first
    | assumption
    | apply R.ite | apply R.eq | apply R.isZ | apply R.l | apply R.r
    | apply R.pair | apply R.hd | apply R.tl | apply R.drop | apply R.nth | apply R.odd
    | apply R.half | apply R.num | apply R.subS | exact R.ff | apply hr)

theorem gipB10_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {p jt jp dp : G.N} {r : G.N → G.B} {fp fjt fjp fdp : X → C.N} {fr : X → C.N → C.B}
    (hp : R.RN p fp) (hjt : R.RN jt fjt) (hjp : R.RN jp fjp) (hdp : R.RN dp fdp)
    (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun x => fr x (fa x))) :
    R.RB (gskB10 G p r jt jp dp) (fun x => gskB10 C (fp x) (fr x) (fjt x) (fjp x) (fdp x)) := by
  change R.RB
    (gskAnd G (G.eq jt (G.num 3)) (gskAnd G (G.odd (gskF2 G jp))
      (gskAnd G (G.odd (gskF3 G jp)) (gskAnd G
        (G.eq (G.l (G.half (gskF2 G jp))) (G.l (G.half (gskF3 G jp)))) (gipB10Rest G p r jp dp))))) _
  exact R.ite (R.eq hjt (R.num 3))
    (R.ite (R.odd (R.l (R.r hjp)))
      (R.ite (R.odd (R.l (R.r (R.r hjp))))
        (R.ite (R.eq (R.l (R.half (R.l (R.r hjp)))) (R.l (R.half (R.l (R.r (R.r hjp))))))
          (gipB10Rest_rel R hp hjp hdp hr) R.ff) R.ff) R.ff) R.ff

/-- Exact ORIGINAL operation-congruence branch, without extra recognition guards. -/
def gipRule10 {g n jt jp dp : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hjt : GinT jt (TmS g (giNatTy g)))
    (hjp : GinT jp (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g))) :
    gsa14NatImp g (gskB10 (gskAlgT g) (giNum g (gskCodePres r15SoundExampleP))
      (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp)
      (gipValue g (gskF2 (gskAlgT g) jp)) (gipValue g (gskF3 (gskAlgT g) jp)) := by
  let B := gskB10 (gskAlgT g) (giNum g (gskCodePres r15SoundExampleP))
    (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP)))) jt jp dp
  let A := gsa14Truth g B
  let E := ext g A
  let nW := gseWkN g A n
  let jtW := gseWkN g A jt
  let jpW := gseWkN g A jp
  let dpW := gseWkN g A dp
  have hp := ginT_num hg (gskCodePres r15SoundExampleP)
  have hr {a : Tm} {fa : Unit → Nat} (ha : (gskRelT g hg).RN a fa) :
      (gskRelT g hg).RB (gskApB g (gskChkI g n (giNum g (gskCodePres r15SoundExampleP))) a)
        (fun _ => false) := gskT_apB hg (gskT_chk hg hn hp) ha
  have hP : GinT B (TmS g (ginBo g)) := gipB10_rel (gskRelT g hg)
    (fp := fun _ => (0 : Nat)) (fjt := fun _ => (0 : Nat))
    (fjp := fun _ => (0 : Nat)) (fdp := fun _ => (0 : Nat)) (fr := fun _ _ => false) hp hjt hjp hdp hr
  have hA := gsa14Truth_typed hg hP
  have hE := ginT_ext hg hA
  have hs := ginT_p hg hA
  have hnW := gseT_wkN hg hA hn
  have hjtW := gseT_wkN hg hA hjt
  have hjpW := gseT_wkN hg hA hjp
  have hdpW := gseT_wkN hg hA hdp
  have eBody := (gipB10_rel (gsa14RelOpen hE hg hs)
    (fp := fun _ => giNum E (gskCodePres r15SoundExampleP))
    (fjt := fun _ => jtW) (fjp := fun _ => jpW) (fdp := fun _ => dpW)
    ⟨hp, ginNumSub hE hg hs _⟩ ⟨hjt, .refl hjtW⟩ ⟨hjp, .refl hjpW⟩ ⟨hdp, .refl hdpW⟩
    (fr := fun _ => gskApB E (gskChkI E nW (giNum E (gskCodePres r15SoundExampleP))))
    (fun ha => ⟨gskT_apB hg (gskT_chk hg hn hp) ha.1,
      gsa14OpenChkAp hE hg hs hn hp ha.1 (.refl hnW) (ginNumSub hE hg hs _) ha.2⟩)).2
  have hInput := ginConv hE (ginT_q hg hA)
    ((gsa14Truth_sub hE hg hs hP).trans (gsa14Truth_cong hE eBody))
  have hpE := ginT_num hE (gskCodePres r15SoundExampleP)
  have hrE {a : Tm} {fa : Unit → Nat} (ha : (gskRelT E hE).RN a fa) :
      (gskRelT E hE).RB (gskApB E (gskChkI E nW (giNum E (gskCodePres r15SoundExampleP))) a)
        (fun _ => false) := gskT_apB hE (gskT_chk hE hnW hpE) ha
  have hRest := gipB10Rest_rel (gskRelT E hE) (fp := fun _ => (0 : Nat)) (fjp := fun _ => (0 : Nat))
    (fdp := fun _ => (0 : Nat)) (fr := fun _ _ => false) hpE hjpW hdpW hrE
  have ha := gskT_L hE (gskT_R hE hjpW)
  have hb := gskT_L hE (gskT_R hE (gskT_R hE hjpW))
  have hF := ginT_eq hE (gskT_L hE (gskT_half hE ha)) (gskT_L hE (gskT_half hE hb))
  have hFR := gskT_ifB hE hF hRest (ginT_false hE)
  have hBFR := gskT_ifB hE (ginT_odd hE hb) hFR (ginT_false hE)
  have hABFR := gskT_ifB hE (ginT_odd hE ha) hBFR (ginT_false hE)
  let p : gsa14BoolProof E (gskB10 (gskAlgT E) (giNum E (gskCodePres r15SoundExampleP))
      (gskApB E (gskChkI E nW (giNum E (gskCodePres r15SoundExampleP)))) jtW jpW dpW) :=
    ⟨gskT_ifB hE (ginT_eq hE hjtW (ginT_num hE 3)) hABFR (ginT_false hE), _, hInput⟩
  let pp := gsa14FragAndProofR hE (ginT_eq hE hjtW (ginT_num hE 3)) hABFR p
  let pa := gsa14FragAndProofL hE (ginT_odd hE ha) hBFR pp
  let tail := gsa14FragAndProofR hE (ginT_odd hE ha) hBFR pp
  let pb := gsa14FragAndProofL hE (ginT_odd hE hb) hFR tail
  let pf := gsa14FragAndProofL hE hF hRest (gsa14FragAndProofR hE (ginT_odd hE hb) hFR tail)
  let w := gipHeadCongruence hE ha hb pa pb pf
  have hL := gipValue_typed hg (gskT_L hg (gskT_R hg hjp))
  have hR := gipValue_typed hg (gskT_L hg (gskT_R hg (gskT_R hg hjp)))
  have eJP := Derivable.refl hjpW
  have eLeft := gsa14OL hE hg hs (gskT_R hg hjp) (gsa14OR hE hg hs hjp eJP)
  have eRight := gsa14OL hE hg hs (gskT_R hg (gskT_R hg hjp))
    (gsa14OR hE hg hs (gskT_R hg hjp) (gsa14OR hE hg hs hjp eJP))
  exact gsa14NatImpIntro hg hP hL hR
    (gsa14NatEqConvert hE w (gslT_subN hE hg hs hL) (gslT_subN hE hg hs hR)
      (gipValue_sub hE hg hs (gskT_L hg (gskT_R hg hjp)) eLeft).symm
      (gipValue_sub hE hg hs (gskT_L hg (gskT_R hg (gskT_R hg hjp))) eRight).symm)

end Gat
end TreeCalculus
