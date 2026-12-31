/-
# Actual decoding steps with separate original-code and suffix inputs

The packed recursion is related to this two-input step by actual identity
transport along the two Cantor projection proofs. It is not changed by
declaring those projections judgementally equal to their inputs.

* **`gsa14WordTZSub`**: arbitrary open substitution for the literal step
  with separate original-code and suffix arguments.
* **`gsa14WordDecSuccId`**: the actual successor decoder has an internal
  identity with the separate-input step, at every open fuel/code/suffix.

Not proved here. Numeric fragment certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordSelect

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14WordTZA (G : GskAlg) (ifN : G.B → G.N → G.N → G.N) (dbl succ : G.N → G.N)
    (r : G.N → G.N) (t z : G.N) : G.N :=
  let op := G.l (G.half t)
  let args := G.r (G.half t)
  ifN (G.odd t) (ifN (G.eq op (G.num 1)) z
    (r (G.pair (G.hd args) (r (G.pair (G.hd (G.tl args)) z)))))
    (ifN (G.eq t (G.num 0)) (dbl z) (succ (dbl z)))

theorem gsa14WordTZA_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {ifG : G.B → G.N → G.N → G.N} {ifC : C.B → C.N → C.N → C.N}
    {dblG succG : G.N → G.N} {dblC succC : C.N → C.N}
    {r : G.N → G.N} {fr : X → C.N → C.N} {t z : G.N} {ft fz : X → C.N}
    (hif : ∀ {b fb a fa c fc}, R.RB b fb → R.RN a fa → R.RN c fc →
      R.RN (ifG b a c) (fun x => ifC (fb x) (fa x) (fc x)))
    (hdbl : ∀ {a fa}, R.RN a fa → R.RN (dblG a) (fun x => dblC (fa x)))
    (hsucc : ∀ {a fa}, R.RN a fa → R.RN (succG a) (fun x => succC (fa x)))
    (hr : ∀ {a fa}, R.RN a fa → R.RN (r a) (fun x => fr x (fa x))) (ht : R.RN t ft) (hz : R.RN z fz) :
    R.RN (gsa14WordTZA G ifG dblG succG r t z)
      (fun x => gsa14WordTZA C ifC dblC succC (fr x) (ft x) (fz x)) := by
  simp only [gsa14WordTZA]
  repeat' (first
    | assumption
    | apply hif | apply hdbl | apply hsucc | apply hr
    | apply R.eq | apply R.odd | apply R.l | apply R.r | apply R.half
    | apply R.pair | apply R.hd | apply R.tl | apply R.num)

def gsa14WordTZ (g f t z : Tm) : Tm :=
  gsa14WordTZA (gskAlgT g) (gskIfN g) (ginDblI g) (giSucc g) (gskApN g f) t z

section
variable {g d s f t z f' t' z' a b n : Tm}

theorem gsa14WordTZ_typed (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordTZ g f t z) (TmS g (giNatTy g)) :=
  gsa14WordTZA_rel (gskRelT g hg) (ifC := fun _ a _ => a) (dblC := fun a => a) (succC := fun a => a)
    (fr := fun _ a => a) (ft := fun _ => (gskAlgOf gskNice).num 0) (fz := fun _ => (gskAlgOf gskNice).num 0)
    (fun hb ha hc => gskT_ifN hg hb ha hc) (fun ha => ginT_dbl hg ha) (fun ha => ginT_succ hg ha)
    (fun ha => gskT_apN hg hf ha) ht hz

theorem gsa14WordTZSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (ht : GinT t (TmS d (giNatTy d))) (hz : GinT z (TmS d (giNatTy d)))
    (ef : GinE (gsa14NSub g d s f) f' (TmS g (gskNN g)))
    (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g)))
    (ez : GinE (gsa14SN g d s z) z' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14WordTZ d f t z)) (gsa14WordTZ g f' t' z') (TmS g (giNatTy g)) :=
  (gsa14WordTZA_rel (gsa14RelOpen hg hd hs)
    (ifC := gskIfN g) (dblC := ginDblI g) (succC := giSucc g)
    (r := gskApN d f) (fr := fun _ => gskApN g f') (ft := fun _ => t') (fz := fun _ => z')
    (fun hb ha hc => ⟨gskT_ifN hd hb.1 ha.1 hc.1, gsa14OIfN hg hd hs ha.1 hc.1 hb.1 ha.2 hc.2 hb.2⟩)
    (fun ha => ⟨ginT_dbl hd ha.1, gsa14ODbl hg hd hs ha.1 ha.2⟩)
    (fun ha => ⟨ginT_succ hd ha.1, gsa14OSucc hg hd hs ha.1 ha.2⟩)
    (fun ha => ⟨gskT_apN hd hf ha.1, (gsa14NAplSub hg hd hs hf ha.1).trans
      (gsa14NAplCong hg ef ha.2 (gslT_subN hg hd hs ha.1))⟩) ⟨ht, et⟩ ⟨hz, ez⟩).2

def gsa14WordTZFirst (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hz : GinT z (TmS g (giNatTy g))) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gsa14WordTZ g f a z) (gsa14WordTZ g f b z) := by
  have hE := ginT_NE hg
  have hfw := gsa14NSubT hE hg (ginT_p hg (ginT_nat hg)) hf
  have hzw := gseT_WN hg hz
  have hq := ginT_qN hg
  have hBody := gsa14WordTZ_typed hE hfw hq hzw
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14WordTZSub hg hE (ginT_sgN hg hx) hfw hq hzw
      (gsa14WordWeakCancel hg hf hx) (ginS_qN hg hx) (gseS_wkSgN hg (ginT_nat hg) hz hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg hBody w)
    (gsa14WordTZ_typed hg hf w.left hz) (gsa14WordTZ_typed hg hf w.right hz) (eAt w.left) (eAt w.right)

def gsa14WordTZSecond (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ht : GinT t (TmS g (giNatTy g))) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gsa14WordTZ g f t a) (gsa14WordTZ g f t b) := by
  have hE := ginT_NE hg
  have hfw := gsa14NSubT hE hg (ginT_p hg (ginT_nat hg)) hf
  have htw := gseT_WN hg ht
  have hq := ginT_qN hg
  have hBody := gsa14WordTZ_typed hE hfw htw hq
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14WordTZSub hg hE (ginT_sgN hg hx) hfw htw hq
      (gsa14WordWeakCancel hg hf hx) (gseS_wkSgN hg (ginT_nat hg) ht hx) (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg hBody w)
    (gsa14WordTZ_typed hg hf ht w.left) (gsa14WordTZ_typed hg hf ht w.right) (eAt w.left) (eAt w.right)

/-- The actual packed step agrees internally with its separate-code/suffix interface. -/
def gsa14WordDepair (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatEq g
      (gsa14WordStepA (gskAlgT g) (gskIfN g) (ginDblI g) (giSucc g) (gskApN g f) (gskPairI g t z))
      (gsa14WordTZ g f t z) :=
  gsa14NatEqTrans hg
    (gsa14WordTZFirst hg hf (gskT_R hg (gskT_pair hg ht hz)) (gsa14NatEqPairL hg ht hz))
    (gsa14WordTZSecond hg hf ht (gsa14NatEqPairR hg ht hz))

/-- Actual successor decoding, with the projections resolved only by internal identities. -/
def gsa14WordDecSuccId (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g))) :
    gsa14NatEq g (gsa14WordDecI g (giSucc g n) t z) (gsa14WordTZ g (gsa14WordFun g n) t z) := by
  have hf := gsa14WordFun_typed hg hn
  have hp := gskT_pair hg ht hz
  have hD := gsa14WordDec_typed hg (ginT_succ hg hn) ht hz
  have hS := gsa14WordTZ_typed hg hf (gskT_L hg hp) (gskT_R hg hp)
  exact gsa14NatEqTrans hg (gsa14NatEqOf hg hD hS (gsa14WordFunSuccAp hg hn hp)) (gsa14WordDepair hg hf ht hz)

end
end Gat
end TreeCalculus
