/-
# A drop-in compiled exact-size search with binary budget input

A first-order predecessor loop converts the original binary grade numeral
into the unary generation budget. It then invokes the direct exact-size
search. This replacement has exactly the original search input shape; it
never constructs the old height enumeration.

* **`gsc14BinarySearch_tt`**, **`gsc14BinarySearch_ff`** agree with the old
  bounded-provability answers on the same original input.
* **`gsc14BinarySearch_cost`** bounds every counted replacement run by an
  arithmetic expression in axiom size, numeral size and proof budget.

Not proved here. No tight runtime comparison or elementary simplification of
the checker majorant is claimed.
-/
import TreeCalculus.GatSearchClosedSizedSearch

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gsc14UnaryF : Tree.FO :=
  .case (.call 4 (.var 0)) (.stem (.call 25 (.call 12 (.var 0)))) .leaf .leaf

def gsc14BinarySearchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 24 (.fork (.var 3) (.fork (.var 1)
        (.fork (.call 25 (.var 1)) (.var 0))))))

def gsc14BinaryProgram : List Tree.FO :=
  gsc14SizedProgram++[gsc14UnaryF,gsc14BinarySearchF]

theorem gsc14BinaryLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gsc14SizedProgram env e r k) : Tree.gcRunLe gsc14BinaryProgram env e r k := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    have hi := (List.getElem?_eq_some_iff.mp hf).1
    exact .call ia (by unfold gsc14BinaryProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gsc14UnaryCost : Nat→Nat→Nat
  | 0,Z => 100*(Z+1)+1000
  | k+1,Z => gsc14UnaryCost k (Z+1)+100*(Z+1)+10000*4^Z+1000

theorem gsc14Unary_run : ∀ (k : Nat) (kN : Tree) (Z : Nat), gpwVal kN=k → kN.size≤Z →
    Tree.gcRunLe gsc14BinaryProgram [kN] gsc14UnaryF (Tree.num k) (gsc14UnaryCost k Z)
  | 0,kN,Z,hv,hz => by
    have iz := gsc14BinaryLift (gsc14Lift (gsuZero_cost kN))
    have he : gpwZeroB kN=true := by rw [gpwZeroB_eq]; exact decide_eq_true hv
    rw [he] at iz
    have iz' := Tree.gcRunLe.weaken iz (show 100*(Tree.gcSz kN+1)≤100*(Z+1) by rw [gsc14Sz]; omega)
    simp only [Tree.num,gsc14UnaryCost]
    gc_run
  | k+1,kN,Z,hv,hz => by
    have iz := gsc14BinaryLift (gsc14Lift (gsuZero_cost kN))
    have he : gpwZeroB kN=false := by rw [gpwZeroB_eq]; exact decide_eq_false (by omega)
    rw [he] at iz
    have iz' := Tree.gcRunLe.weaken iz (show 100*(Tree.gcSz kN+1)≤100*(Z+1) by rw [gsc14Sz]; omega)
    have id := gsc14BinaryLift (gsc14Lift (gsuDec_cost kN))
    have hd := gsc14Dec_cost kN
    have hp := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by omega : 0<4) hz)
    have id' := Tree.gcRunLe.weaken id (show gsuDecCost kN≤10000*4^Z by omega)
    have hsz := gsc14Dec_size kN
    have ih := gsc14Unary_run k (gpwDec kN) (Z+1) (by rw [gpwDec_val,hv]; omega) (by omega)
    simp only [Tree.num,gsc14UnaryCost]
    gc_run

def gsc14BinarySearchT : Tree := Tree.fxEntry gsc14BinaryProgram 26

def gsc14BinarySearchBound (A Z k : Nat) : Nat :=
  437*(gsc14UnaryCost k Z+gsc14SizedAllCost k+
    gsuAnyCost (gsc14AcceptBound A Z k) (gsc14AllCount k)+2000)+18

theorem gsc14BinarySearch_run (Ax kN s : Tree) :
    Tree.gcRunLe gsc14BinaryProgram [.fork Ax (.fork kN s)] gsc14BinarySearchF
      (gtBool (gpwSearch Ax (gpwVal kN) s))
      (gsc14UnaryCost (gpwVal kN) kN.size+gsc14SizedAllCost (gpwVal kN)+
        gsuAnyCost (gsc14AcceptBound Ax.size kN.size (gpwVal kN)) (gsc14AllCount (gpwVal kN))+2000) := by
  have iu := gsc14Unary_run (gpwVal kN) kN kN.size rfl (Nat.le_refl _)
  have is := gsc14BinaryLift (gsc14SizedSearch_run Ax kN s (gpwVal kN) rfl)
  unfold gsc14SizedQuery at is
  gc_run

theorem gsc14Binary_vars : ∀ (f : Nat) (body : Tree.FO),
    gsc14BinaryProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gsc14BinaryProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

theorem gsc14BinarySearch_tree (Ax kN s : Tree) : ∃ m,
    Tree.EvalC gsc14BinarySearchT (.fork Ax (.fork kN s))
      (gtBool (gpwSearch Ax (gpwVal kN) s)) m ∧
      m≤gsc14BinarySearchBound Ax.size kN.size (gpwVal kN) := by
  obtain ⟨j,w,hc,hj⟩ := (gsc14BinarySearch_run Ax kN s).toRunC
  have hw := (Tree.gcRunC_le (P := gsc14BinaryProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsc14Binary_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := gsc14BinaryProgram) (f := 26) (body := gsc14BinarySearchF) rfl hc
  refine ⟨_,he,?_⟩
  have hm := Nat.mul_le_mul_left 437 hj
  simp only [gsc14BinarySearchBound]
  omega

theorem gsc14BinarySearch_cost {Ax kN s r : Tree} {m : Nat}
    (h : Tree.EvalC gsc14BinarySearchT (.fork Ax (.fork kN s)) r m) :
    m≤gsc14BinarySearchBound Ax.size kN.size (gpwVal kN) := by
  obtain ⟨j,hj,hb⟩ := gsc14BinarySearch_tree Ax kN s
  have hm := (Tree.EvalC.det h hj).2
  omega

theorem gsc14BinarySearch_tt {Ax kN s : Tree} :
    Tree.Eval gsc14BinarySearchT (.fork Ax (.fork kN s)) Tree.tt ↔ gpwPrv Ax (gpwVal kN) s := by
  obtain ⟨m,hm,_⟩ := gsc14BinarySearch_tree Ax kN s
  constructor
  · intro h
    have he := Tree.Eval.det h hm.eval
    apply gpwSearch_iff.1
    cases hq : gpwSearch Ax (gpwVal kN) s with
    | false => rw [hq] at he; cases he
    | true => rfl
  · intro hp
    have hb := gpwSearch_iff.2 hp
    simpa only [hb,gtBool,Tree.tt,Tree.ff] using hm.eval

theorem gsc14BinarySearch_ff {Ax kN s : Tree} :
    Tree.Eval gsc14BinarySearchT (.fork Ax (.fork kN s)) Tree.ff ↔ ¬ gpwPrv Ax (gpwVal kN) s := by
  obtain ⟨m,hm,_⟩ := gsc14BinarySearch_tree Ax kN s
  constructor
  · intro h hp
    have he := Tree.Eval.det h ((gsc14BinarySearch_tt).2 hp)
    cases he
  · intro hp
    cases hq : gpwSearch Ax (gpwVal kN) s with
    | false => rw [hq] at hm; exact hm.eval
    | true => exact False.elim (hp (gpwSearch_iff.1 hq))

theorem gsc14BinarySearch_equiv {Ax kN s : Tree} :
    (Tree.Eval gsc14BinarySearchT (.fork Ax (.fork kN s)) Tree.tt ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.tt) ∧
    (Tree.Eval gsc14BinarySearchT (.fork Ax (.fork kN s)) Tree.ff ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.ff) := by
  constructor
  · rw [gsc14BinarySearch_tt,gpwSearchT_tt]
  · rw [gsc14BinarySearch_ff,gpwSearchT_ff]

theorem gsc14BinarySearch_positive_example :
    Tree.Eval gsc14BinarySearchT (.fork .leaf (.fork (gpwN 5)
      (gpwImp .leaf (gpwImp .leaf .leaf)))) Tree.tt := by
  apply gsc14BinarySearch_tt.2
  rw [gpwVal_N]
  exact ⟨gpwPK .leaf .leaf,5,GpwChkR.k .leaf .leaf .leaf,by omega⟩

end Gat
end TreeCalculus
