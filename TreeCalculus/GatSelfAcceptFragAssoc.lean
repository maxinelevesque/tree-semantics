/-
# Actual ordered associativity action from original numeric syntax guards

The two inner multiplication codes are recognized at the same global
syntax budget. Actual local composition identities expand both sides;
actual `J` congruence aligns the three ordered original leaf codes.

* **`gsa14FragAssocAction`**: an actual decoder identity for original monoid
  axiom index five, with no word-equality or decoded-value premise.

Not proved here. The numeric certificate induction or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragUnit

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g m a b σ z : Tm}

def gsa14FragAssocGuards (g m a b σ : Tm) : List Tm :=
  let G := gskAlgT g
  let al := gsa14FragLeft G a
  let br := gsa14FragRight G b
  [gsa14FragBinary G a, gsa14FragBinary G b, gsa14FragBinary G al, gsa14FragBinary G br,
    gsa14MonTOKI g m al, gsa14MonTOKI g m br,
    ginEqI g (gsa14FragLeft G al) (gsa14FragLeft G b),
    ginEqI g (gsa14FragRight G al) (gsa14FragLeft G br),
    ginEqI g (gsa14FragRight G a) (gsa14FragRight G br),
    ginEqI g (ginHdI g σ) (gsa14FragLeft G al),
    ginEqI g (ginHdI g (ginTlI g σ)) (gsa14FragRight G al),
    ginEqI g (ginHdI g (ginTlI g (ginTlI g σ))) (gsa14FragRight G a),
    giIsZeroI g (ginTlI g (ginTlI g (ginTlI g σ))),
    gskNand G (giIsZeroI g σ) (ginEqI g (giNum g 0) (giNum g 0)),
    gskNand G (giIsZeroI g (ginTlI g σ)) (ginEqI g (giNum g 0) (giNum g 0)),
    gskNand G (giIsZeroI g (ginTlI g (ginTlI g σ))) (ginEqI g (giNum g 0) (giNum g 0))]

theorem gsa14FragAssocGuards_typed (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) :
    ∀ q, q ∈ gsa14FragAssocGuards g m a b σ → GinT q (TmS g (ginBo g)) := by
  have hAL := gsa14FragLeft_typed hg ha
  have hBR := gsa14FragRight_typed hg hb
  have hALL := gsa14FragLeft_typed hg hAL
  have hALR := gsa14FragRight_typed hg hAL
  have hAR := gsa14FragRight_typed hg ha
  have hBL := gsa14FragLeft_typed hg hb
  have hBRL := gsa14FragLeft_typed hg hBR
  have hBRR := gsa14FragRight_typed hg hBR
  have hS1 := ginT_tl hg hσ
  have hS2 := ginT_tl hg hS1
  have hS3 := ginT_tl hg hS2
  have hTrue := ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  intro q hq
  simp only [gsa14FragAssocGuards] at hq
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg ha
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg hb
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg hAL
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg hBR
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14MonTOK_typed hg hm hAL
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14MonTOK_typed hg hm hBR
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg hALL hBL
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg hALR hBRL
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg hAR hBRR
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (ginT_hd hg hσ) hALL
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (ginT_hd hg hS1) hALR
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (ginT_hd hg hS2) hAR
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_isZero hg hS3
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gskT_ifB hg (ginT_isZero hg hσ) (ginT_false hg) hTrue
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gskT_ifB hg (ginT_isZero hg hS1) (ginT_false hg) hTrue
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gskT_ifB hg (ginT_isZero hg hS2) (ginT_false hg) hTrue
  exact False.elim (List.not_mem_nil hq)

def gsa14FragAssocAction (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pA : gsa14BoolProof g (gsa14MonTOKI g m a)) (pB : gsa14BoolProof g (gsa14MonTOKI g m b))
    (pV : gsa14BoolProof g (gsa14FragAssoc (gskAlgT g) (gsa14MonTOKI g m) a b σ)) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hAL := gsa14FragLeft_typed hg ha
  have hBR := gsa14FragRight_typed hg hb
  have hALL := gsa14FragLeft_typed hg hAL
  have hALR := gsa14FragRight_typed hg hAL
  have hAR := gsa14FragRight_typed hg ha
  have hBL := gsa14FragLeft_typed hg hb
  have hBRL := gsa14FragLeft_typed hg hBR
  have hBRR := gsa14FragRight_typed hg hBR
  let guards := gsa14FragAssocGuards g m a b σ
  have hGuards := gsa14FragAssocGuards_typed hg hm ha hb hσ
  let pBinA := gsa14FragAndsNth hg guards hGuards 0 pV
  let pBinB := gsa14FragAndsNth hg guards hGuards 1 pV
  let pBinAL := gsa14FragAndsNth hg guards hGuards 2 pV
  let pBinBR := gsa14FragAndsNth hg guards hGuards 3 pV
  let pTAL := gsa14FragAndsNth hg guards hGuards 4 pV
  let pTBR := gsa14FragAndsNth hg guards hGuards 5 pV
  let pEqL := gsa14FragAndsNth hg guards hGuards 6 pV
  let pEqM := gsa14FragAndsNth hg guards hGuards 7 pV
  let pEqR := gsa14FragAndsNth hg guards hGuards 8 pV
  let eCodeL := gsa14NatEqReflect hg hALL hBL pEqL.typed
  let eCodeM := gsa14NatEqReflect hg hALR hBRL pEqM.typed
  let eCodeR := gsa14NatEqReflect hg hAR hBRR pEqR.typed
  have hARz := gsa14WordDec_typed hg hm hAR hz
  have hBRRz := gsa14WordDec_typed hg hm hBRR hz
  have hBRLz := gsa14WordDec_typed hg hm hBRL hBRRz
  let eA := gsa14WordBinaryAction hg hm ha hz pA pBinA
  let eAL := gsa14WordBinaryAction hg hm hAL hARz pTAL pBinAL
  let eLeft := gsa14NatEqTrans hg eA eAL
  let eB := gsa14WordBinaryAction hg hm hb hz pB pBinB
  let eBR := gsa14WordBinaryAction hg hm hBR hz pTBR pBinBR
  let eRight := gsa14NatEqTrans hg eB (gsa14WordDecSecond hg hm hBL eBR)
  let eR := gsa14WordDecFirst hg hm hz eCodeR
  let eM1 := gsa14WordDecSecond hg hm hALR eR
  let eM2 := gsa14WordDecFirst hg hm hBRRz eCodeM
  let eM := gsa14NatEqTrans hg eM1 eM2
  let eL1 := gsa14WordDecSecond hg hm hALL eM
  let eL2 := gsa14WordDecFirst hg hm hBRLz eCodeL
  let eLeaves := gsa14NatEqTrans hg eL1 eL2
  exact gsa14NatEqTrans hg eLeft (gsa14NatEqTrans hg eLeaves (gsa14NatEqSymm hg eRight))

end
end Gat
end TreeCalculus
