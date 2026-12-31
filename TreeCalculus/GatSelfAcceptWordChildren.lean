/-
# Actual recursive syntax proofs from a recognized numeric binary node

The code view supplies only parity, operation index and arity guards.
Actual Boolean identity elimination selects the recognizer's corresponding
branch, and actual conjunction functions extract its two recursive proofs.

* **`gsa14WordBinaryChildren`**: recognition at successor fuel, together
  with the literal binary-code view, gives an actual proof that both
  original child codes are recognized at the predecessor fuel.

Not proved here. The fixed-budget binary action law, uniform numeric
certificate soundness, or arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptWordView
import TreeCalculus.GatSelfAcceptFragBool

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g n t : Tm}

def gsa14WordBinaryChildren (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ht : GinT t (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14MonTOKI g (giSucc g n) t))
    (v : gsa14BoolProof g (gsa14FragBinary (gskAlgT g) t)) :
    gsa14BoolProof g (gskAnd (gskAlgT g)
      (gsa14MonTOKI g n (gsa14FragLeft (gskAlgT g) t))
      (gsa14MonTOKI g n (gsa14FragRight (gskAlgT g) t))) := by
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
  let pOdd := gsa14FragAndsNth hg _ hgs 0 v
  let pOp := gsa14FragAndsNth hg _ hgs 1 v
  have hCA := gsa14MonTOK_typed hg hn (ginT_hd hg hA)
  have hCB := gsa14MonTOK_typed hg hn (ginT_hd hg hT)
  have hKids := gskT_ifB hg hCA hCB (ginT_false hg)
  have hLast := gskT_ifB hg hZTT hKids (ginT_false hg)
  have hTail := gskT_ifB hg hZT (ginT_false hg) hLast
  have hArgs := gskT_ifB hg hZ (ginT_false hg) hTail
  have hOp2 := gskT_ifB hg hEq hArgs (ginT_false hg)
  have hOp1 := gskT_ifB hg hE1 hZ hOp2
  have hVar := gskT_ifB hg (ginT_eq hg ht (ginT_num hg 0)) hTrue (ginT_eq hg ht (ginT_num hg 2))
  let pStep := gsa14BoolProofConvert hg p (gskT_ifB hg hOdd hOp1 hVar) (gsa14MonTOKSucc hg hn ht)
  let eOdd := gsa14BoolSelect hg hOp1 hVar true ⟨hOdd, ginT_true hg, pOdd.term, pOdd.typed⟩
  let eOp1 := gsa14BoolSelect hg hZ hOp2 false (gsa14OpOneFalse hg hO ⟨hEq, pOp.term, pOp.typed⟩)
  let eOp2 := gsa14BoolSelect hg hArgs (ginT_false hg) true ⟨hEq, ginT_true hg, pOp.term, pOp.typed⟩
  let pArgs := gsa14BoolTruthAlong hg eOp2
    (gsa14BoolTruthAlong hg eOp1 (gsa14BoolTruthAlong hg eOdd pStep))
  let pTail := gsa14FragNandProofR hg hZ hTail pArgs
  let pLast := gsa14FragNandProofR hg hZT hLast pTail
  exact gsa14FragAndProofR hg hZTT hKids pLast

end
end Gat
end TreeCalculus
