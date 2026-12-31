/- UNCOMPILED continuation. Actual first-order compiler for every baseline opcode. -/
import TreeCalculus.GatDagRef15RecursiveBase

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def r15RefCanonF : Tree.FO :=
  (.case (.var 0) .leaf (.stem (.call 21 (.var 0))) (.case (.call 21 (.var 0)) .leaf (.fork .leaf (.stem (.var 0))) (.fork .leaf (.fork (.var 1) (.var 0)))))

def r15RefUnwrapF : Tree.FO :=
  (.case (.var 0) .leaf (.case (.var 0) .leaf .leaf (.stem (.var 1))) .leaf)

def r15RefRecMPF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 5) .leaf (.case (.call 0 (.fork (.var 2) (.var 0))) .leaf (.stem (.var 2)) .leaf) .leaf)) .leaf .leaf)) .leaf))

def r15RefRecNecF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.call 5 (.fork (.call 3 (.var 2)) (.var 4))) .leaf (.stem (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.fork .leaf (.var 1)) .leaf)))) .leaf) .leaf)))

def r15RefRecReuseF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.case (.var 1) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 9) (.var 5))) .leaf (.case (.call 0 (.fork (.var 2) (.fork (.stem (.stem .leaf)) (.fork (.var 16) (.fork (.fork .leaf (.var 6)) .leaf))))) .leaf (.case (.call 5 (.fork (.call 3 (.var 15)) (.var 17))) .leaf (.stem (.var 3)) .leaf) .leaf) .leaf)) .leaf .leaf))) .leaf .leaf)) .leaf) .leaf))))

def r15RefRecSealF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 1) (.fork (.stem (.stem .leaf)) (.fork (.var 12) (.fork (.fork .leaf (.var 5)) .leaf))))) .leaf (.stem (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 13) (.fork (.fork .leaf (.var 6)) .leaf))) (.fork (.stem (.stem .leaf)) (.fork (.call 21 (.call 2 (.fork (.var 13) (.call 2 (.fork (.call 2 (.fork (.call 3 (.var 11)) (.call 3 (.var 13)))) (.stem (.stem (.stem .leaf)))))))) (.fork (.fork .leaf (.var 1)) .leaf)))))) .leaf)) .leaf .leaf))) .leaf .leaf)) .leaf)))

def r15RefRecTailF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 5) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 6) (.fork (.stem (.stem .leaf)) (.fork (.var 17) (.fork (.fork .leaf (.var 0)) .leaf))))) .leaf (.case (.call 0 (.fork (.var 2) (.fork .leaf (.fork (.var 7) (.var 6))))) .leaf (.case (.call 5 (.fork (.call 2 (.fork (.call 2 (.fork (.call 3 (.var 17)) (.call 3 (.var 15)))) (.stem (.fork .leaf (.stem .leaf))))) (.var 19))) .leaf (.stem (.var 8)) .leaf) .leaf) .leaf)) .leaf .leaf)) .leaf)) .leaf .leaf)) .leaf)))))

def r15RefRecursiveF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) .leaf (.case (.var 0) (.case (.var 1) .leaf .leaf (.call 23 (.fork (.call 28 (.fork (.var 7) (.var 1))) (.call 28 (.fork (.var 7) (.var 0)))))) (.case (.var 0) (.case (.var 2) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 25 (.fork (.var 3) (.fork (.var 1) (.fork (.call 28 (.fork (.var 10) (.var 1))) (.call 28 (.fork (.var 10) (.var 0))))))))) (.case (.var 0) (.case (.var 3) .leaf .leaf (.call 24 (.fork (.var 1) (.fork (.var 0) (.call 28 (.fork (.var 9) (.var 0))))))) (.case (.var 0) (.case (.var 4) .leaf .leaf (.call 26 (.fork (.var 1) (.fork (.var 0) (.call 28 (.fork (.var 10) (.var 0))))))) (.case (.var 0) (.case (.var 5) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 27 (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.fork (.call 28 (.fork (.var 13) (.var 1))) (.call 28 (.fork (.var 13) (.var 0)))))))))) .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) (.call 22 (.call 10 (.fork (.var 3) (.fork .leaf (.fork (.var 1) (.var 0))))))))

def r15RefRecursiveProgram : List Tree.FO := gpwProg ++
  [r15RefCanonF, r15RefUnwrapF, r15RefRecMPF, r15RefRecNecF,
    r15RefRecReuseF, r15RefRecSealF, r15RefRecTailF, r15RefRecursiveF]

def r15RefRecursiveChecker : Tree := Tree.fxEntry r15RefRecursiveProgram 28

theorem r15RefRecursiveOld_agree {f : Nat} {b : Tree.FO}
    (h : gpwProg[f]? = some b) : r15RefRecursiveProgram[f]? = some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold r15RefRecursiveProgram
  rw [List.getElem?_append_left hf]
  exact h

theorem r15RefRecursiveOld_cost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe r15RefRecursiveProgram env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r15RefRecursiveOld_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

/-- Infer actual call arguments before selecting a run hypothesis. This matters
when two arithmetic calls use the same entry and return the same Boolean. -/
syntax "r15Ref_step" : tactic
macro_rules
  | `(tactic| r15Ref_step) => `(tactic| first
    | exact Tree.gcRunLe.var rfl
    | exact Tree.gcRunLe.leaf
    | (apply Tree.gcRunLe.caseLeaf; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseStem; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseFork; exact Tree.gcRunLe.var rfl)
    | apply Tree.gcRunLe.stem
    | apply Tree.gcRunLe.fork
    | (apply Tree.gcRunLe.caseLeaf
       exact Tree.gcRunLe.call (by repeat r15Ref_step) rfl (by assumption))
    | (apply Tree.gcRunLe.caseStem
       exact Tree.gcRunLe.call (by repeat r15Ref_step) rfl (by assumption))
    | (apply Tree.gcRunLe.caseFork
       exact Tree.gcRunLe.call (by repeat r15Ref_step) rfl (by assumption))
    | exact Tree.gcRunLe.call (by repeat r15Ref_step) rfl (by assumption))

syntax "r15Ref_run" : tactic
macro_rules
  | `(tactic| r15Ref_run) => `(tactic|
      exact Tree.gcRunLe.weaken (by repeat r15Ref_step) (by omega))

def r15RefCanonCost (t : Tree) : Nat := 100*t.size+100

theorem r15RefCanon_cost (t : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [t] r15RefCanonF (r15RefCanon t) (r15RefCanonCost t) := by
  induction t with
  | leaf => unfold r15RefCanonF r15RefCanon r15RefCanonCost; r15Ref_run
  | stem t ih =>
    change Tree.gcRunLe r15RefRecursiveProgram [.stem t] r15RefCanonF
      (.stem (r15RefCanon t)) (100*(t.size+1)+100)
    simp only [r15RefCanonCost] at ih
    unfold r15RefCanonF
    r15Ref_run
  | fork a t ia ih =>
    simp only [r15RefCanonCost] at ih
    cases he : r15RefCanon t <;> rw [he] at ih <;>
      simp only [r15RefCanon, he, r15RefCanonCost, Tree.size] <;>
      unfold r15RefCanonF <;> r15Ref_run

theorem r15RefUnwrap_cost (s c : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.stem (.fork s c)] r15RefUnwrapF (.stem s) 1000 := by
  unfold r15RefUnwrapF
  r15Ref_run

theorem r15RefMP_cost (A B : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork (.stem (gpwImp A B)) (.stem A)]
      r15RefRecMPF (.stem B) (40*Tree.gcSz A+10000) := by
  have ie := r15RefRecursiveOld_cost (gsuEq_cost A A)
  simp only [] at ie
  unfold r15RefRecMPF gpwImp
  r15Ref_run

def r15RefNecWork (kN p : Tree) : Nat :=
  gsuSizeBCost p+gsuLLCost (gpwSizeB p) kN+10000

theorem r15RefNec_cost (kN p s : Tree) (hk : p.size ≤ gpwVal kN) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork kN (.fork p (.stem s))]
      r15RefRecNecF (.stem (gpwQ kN s)) (r15RefNecWork kN p) := by
  have iz := r15RefRecursiveOld_cost (gsuSizeB_cost p)
  have il := r15RefRecursiveOld_cost (gsuLL_cost (gpwSizeB p) kN).1
  have hb : (gpwLL (gpwSizeB p) kN).1 = true := by simp [gpwLL_eq, gpwSizeB_val, hk]
  rw [hb] at il
  unfold r15RefRecNecF r15RefNecWork gpwQ gpwBox
  r15Ref_run

def r15RefReuseWork (kN p lam : Tree) : Nat :=
  40*Tree.gcSz lam+40*Tree.gcSz (gpwQ kN lam)+r15RefNecWork kN p+10000

theorem r15RefReuse_cost (kN p lam psi : Tree) (hk : p.size ≤ gpwVal kN) :
    Tree.gcRunLe r15RefRecursiveProgram
      [.fork kN (.fork p (.fork (.stem lam) (.stem (gpwImp lam (gpwImp (gpwQ kN lam) psi)))))]
      r15RefRecReuseF (.stem psi) (r15RefReuseWork kN p lam) := by
  have i1 := r15RefRecursiveOld_cost (gsuEq_cost lam lam)
  have i2 := r15RefRecursiveOld_cost (gsuEq_cost (gpwQ kN lam) (gpwQ kN lam))
  have iz := r15RefRecursiveOld_cost (gsuSizeB_cost p)
  have il := r15RefRecursiveOld_cost (gsuLL_cost (gpwSizeB p) kN).1
  have hb : (gpwLL (gpwSizeB p) kN).1 = true := by simp [gpwLL_eq, gpwSizeB_val, hk]
  rw [hb] at il
  simp only [] at i1
  simp only [] at i2
  unfold r15RefRecReuseF r15RefReuseWork r15RefNecWork gpwImp gpwQ gpwBox at *
  r15Ref_run

def r15RefSealWork (kN q lam : Tree) : Nat :=
  40*Tree.gcSz (gpwQ kN lam)+gsuSizeBCost q+gsuSizeBCost kN+
  gsuAddCost (gpwSizeB q) (gpwSizeB kN)+
  gsuAddCost (gpwAdd (gpwSizeB q) (gpwSizeB kN)) gpwSeven+
  gsuAddCost kN (r15RefRecDelta kN q)+
  r15RefCanonCost (gpwAdd kN (r15RefRecDelta kN q))+10000

theorem r15RefSeal_cost (kN q lam psi : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram
      [.fork kN (.fork q (.stem (gpwImp lam (gpwImp (gpwQ kN lam) psi))))]
      r15RefRecSealF
      (.stem (gpwImp (gpwQ kN lam) (gpwBx (gpwVal kN+q.size+kN.size+7) psi)))
      (r15RefSealWork kN q lam) := by
  have ie := r15RefRecursiveOld_cost (gsuEq_cost (gpwQ kN lam) (gpwQ kN lam))
  have izq := r15RefRecursiveOld_cost (gsuSizeB_cost q)
  have izk := r15RefRecursiveOld_cost (gsuSizeB_cost kN)
  have ia := r15RefRecursiveOld_cost (gsuAdd_cost (gpwSizeB q) (gpwSizeB kN))
  have ib := r15RefRecursiveOld_cost (gsuAdd_cost (gpwAdd (gpwSizeB q) (gpwSizeB kN)) gpwSeven)
  have ic := r15RefRecursiveOld_cost (gsuAdd_cost kN (r15RefRecDelta kN q))
  have ine := r15RefCanon_cost (gpwAdd kN (r15RefRecDelta kN q))
  have he : r15RefCanon (gpwAdd kN (r15RefRecDelta kN q)) =
      gpwN (gpwVal kN+q.size+kN.size+7) := by
    rw [r15RefCanon_eq, gpwAdd_val, r15RefRecDelta_val]
    congr 1
    omega
  rw [he] at ine
  simp only [] at ie
  unfold r15RefRecSealF r15RefSealWork r15RefRecDelta gpwImp gpwQ gpwBox gpwBx gpwSeven at *
  r15Ref_run

def r15RefTailWork (kN p q box psi lam : Tree) : Nat :=
  40*Tree.gcSz (gpwQ kN lam)+40*Tree.gcSz (gpwImp box psi)+
  gsuSizeBCost p+gsuSizeBCost q+
  gsuAddCost (gpwSizeB p) (gpwSizeB q)+
  gsuAddCost (gpwAdd (gpwSizeB p) (gpwSizeB q)) gpwFive+
  gsuLLCost (r15RefRecTailGrade p q) kN+10000

theorem r15RefTail_cost (kN p q lam psi : Tree) (hk : p.size+q.size+5 ≤ gpwVal kN) :
    Tree.gcRunLe r15RefRecursiveProgram
      [.fork kN (.fork p (.fork q (.fork (.stem (gpwImp (gpwQ kN lam) psi))
        (.stem (gpwImp (gpwImp (gpwQ kN lam) psi) lam)))))]
      r15RefRecTailF (.stem psi) (r15RefTailWork kN p q (gpwQ kN lam) psi lam) := by
  have ie := r15RefRecursiveOld_cost (gsuEq_cost (gpwQ kN lam) (gpwQ kN lam))
  have ie2 := r15RefRecursiveOld_cost
    (gsuEq_cost (gpwImp (gpwQ kN lam) psi) (gpwImp (gpwQ kN lam) psi))
  have izp := r15RefRecursiveOld_cost (gsuSizeB_cost p)
  have izq := r15RefRecursiveOld_cost (gsuSizeB_cost q)
  have ia := r15RefRecursiveOld_cost (gsuAdd_cost (gpwSizeB p) (gpwSizeB q))
  have ib := r15RefRecursiveOld_cost (gsuAdd_cost (gpwAdd (gpwSizeB p) (gpwSizeB q)) gpwFive)
  have il := r15RefRecursiveOld_cost (gsuLL_cost (r15RefRecTailGrade p q) kN).1
  have hb : (gpwLL (r15RefRecTailGrade p q) kN).1 = true := by
    simp [gpwLL_eq, r15RefRecTailGrade_val, hk]
  rw [hb] at il
  simp only [] at ie
  simp only [] at ie2
  unfold r15RefRecTailF r15RefTailWork r15RefRecTailGrade gpwImp gpwQ gpwBox gpwFive at *
  r15Ref_run

end Gat
end TreeCalculus
