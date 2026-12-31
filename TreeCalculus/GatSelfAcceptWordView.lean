/-
# Actual word-step equations from syntactic unit and multiplication views

Only parser guards and original operation indices are premises. Boolean
guard truth is eliminated by actual identity proofs. No decoder equality
or flattened-word equality is assumed by either view.

* **`gsa14WordTZUnit`**: a syntactic unit view gives an actual identity
  between the decoding step and its suffix.
* **`gsa14WordTZBinary`**: a syntactic binary-multiplication view gives an
  actual identity with the decoder's two-child composition action.

Not proved here. Fixed-budget monoid laws or numeric fragment certificate
soundness, or inversion of arbitrary recognized numeric codes.
-/
import TreeCalculus.GatSelfAcceptWordTZ
import TreeCalculus.GatSelfAcceptFragLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g a b f t z : Tm}

def gsa14NatEqTest (hg : GinT g Con) (w : gsa14NatEq g a b) (i : Nat) :
    gsa14BoolEq g (ginEqI g a (giNum g i)) (ginEqI g b (giNum g i)) := by
  have hE := ginT_NE hg
  have hq := ginT_qN hg
  have hi := ginT_num hE i
  have hBody := ginT_eq hE hq hi
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OEq hg hE (ginT_sgN hg hx) hq hi (ginS_qN hg hx) (ginNumSub hg hE (ginT_sgN hg hx) i)
  exact gsa14BoolEqConvert hg (gsa14BoolEqMapBody hg hBody w)
    (ginT_eq hg w.left (ginT_num hg i)) (ginT_eq hg w.right (ginT_num hg i)) (eAt w.left) (eAt w.right)

def gsa14OpOneFalse (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (ginEqI g a (giNum g 2))) :
    gsa14BoolEq g (ginEqI g a (giNum g 1)) (ginFf g) := by
  have e := gsa14NatEqReflect hg ha (ginT_num hg 2) p.typed
  have e1 := gsa14NatEqTest hg e 1
  exact gsa14BoolEqConvert hg e1 e1.left (ginT_false hg) (.refl e1.left) (gsa14EqNum hg 2 1)

/-- Literal unit-view guards select the suffix branch by actual identity transport. -/
def gsa14WordTZUnit (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14FragUnit (gskAlgT g) t)) : gsa14NatEq g (gsa14WordTZ g f t z) z := by
  have hH := gskT_half hg ht
  have hO := gskT_L hg hH
  have hA := gskT_R hg hH
  have hOdd := ginT_odd hg ht
  have hEq := ginT_eq hg hO (ginT_num hg 1)
  have hZero := ginT_isZero hg hA
  have hgs : ∀ b, b ∈ [ginOddI g t, ginEqI g (gskLI g (gskHalfI g t)) (giNum g 1),
      giIsZeroI g (gskRI g (gskHalfI g t))] → GinT b (TmS g (ginBo g)) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hOdd
    · exact hEq
    · exact hZero
  have pO := gsa14FragAndsNth hg _ hgs 0 p
  have pE := gsa14FragAndsNth hg _ hgs 1 p
  have hM := gsa14WordMulAct_typed hg hf (ginT_hd hg hA) (ginT_hd hg (ginT_tl hg hA)) hz
  have hI := gskT_ifN hg hEq hz hM
  have hV := gskT_ifN hg (ginT_eq hg ht (ginT_num hg 0)) (ginT_dbl hg hz) (ginT_succ hg (ginT_dbl hg hz))
  have eO := gsa14NatSelect hg hI hV true ⟨hOdd, ginT_true hg, pO.term, pO.typed⟩
  have eU := gsa14NatSelect hg hz hM true ⟨hEq, ginT_true hg, pE.term, pE.typed⟩
  exact gsa14NatEqTrans hg eO eU

/-- The literal multiplication-view guards select the two-child composition step. -/
def gsa14WordTZBinary (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ht : GinT t (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14FragBinary (gskAlgT g) t)) :
    gsa14NatEq g (gsa14WordTZ g f t z)
      (gsa14WordMulAct g f (gsa14FragLeft (gskAlgT g) t) (gsa14FragRight (gskAlgT g) t) z) := by
  have hH := gskT_half hg ht
  have hO := gskT_L hg hH
  have hA := gskT_R hg hH
  have hT := ginT_tl hg hA
  have hTT := ginT_tl hg hT
  have hOdd := ginT_odd hg ht
  have hEq := ginT_eq hg hO (ginT_num hg 2)
  have hE1 := ginT_eq hg hO (ginT_num hg 1)
  have hTrue := ginT_eq hg (ginT_num hg 0) (ginT_num hg 0)
  have hZ := ginT_isZero hg hA
  have hZT := ginT_isZero hg hT
  have hZTT := ginT_isZero hg hTT
  have hgs : ∀ b, b ∈ [ginOddI g t, ginEqI g (gskLI g (gskHalfI g t)) (giNum g 2),
      gskNand (gskAlgT g) (giIsZeroI g (gskRI g (gskHalfI g t))) (ginEqI g (giNum g 0) (giNum g 0)),
      gskNand (gskAlgT g) (giIsZeroI g (ginTlI g (gskRI g (gskHalfI g t)))) (ginEqI g (giNum g 0) (giNum g 0)),
      giIsZeroI g (ginTlI g (ginTlI g (gskRI g (gskHalfI g t))))] → GinT b (TmS g (ginBo g)) := by
    intro b hb
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact hOdd
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact hEq
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact gskT_ifB hg hZ (ginT_false hg) hTrue
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact gskT_ifB hg hZT (ginT_false hg) hTrue
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact hZTT
    exact False.elim (List.not_mem_nil hb)
  have pO := gsa14FragAndsNth hg _ hgs 0 p
  have pE := gsa14FragAndsNth hg _ hgs 1 p
  have eNotOne := gsa14OpOneFalse hg hO ⟨hEq, pE.term, pE.typed⟩
  have hM := gsa14WordMulAct_typed hg hf (ginT_hd hg hA) (ginT_hd hg hT) hz
  have hI := gskT_ifN hg hE1 hz hM
  have hV := gskT_ifN hg (ginT_eq hg ht (ginT_num hg 0)) (ginT_dbl hg hz) (ginT_succ hg (ginT_dbl hg hz))
  have eO := gsa14NatSelect hg hI hV true ⟨hOdd, ginT_true hg, pO.term, pO.typed⟩
  have eM := gsa14NatSelect hg hz hM false eNotOne
  exact gsa14NatEqTrans hg eO eM

end
end Gat
end TreeCalculus
