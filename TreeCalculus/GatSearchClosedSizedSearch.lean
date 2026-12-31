/-
# Answer-equivalent compiled search over exact-size strata

This replacement generates exact-size candidates directly and runs the same
acceptance checker as the original search. Its input includes a unary size
budget and a binary grade budget with equal numeric value. All runtime
claims in this module concern the replacement, not the original generator.

* **`gsc14SizedSearch_tt`**, **`gsc14SizedSearch_ff`** characterize actual
  compiled answers by the same bounded provability predicate as before.
* **`gsc14SizedSearch_equiv`** gives both answer equivalences to the original
  search at the same proof budget.
* **`gsc14SizedSearch_cost`** gives a target-independent arithmetic bound on
  every counted replacement run.

Not proved here. A compact exponential upper bound on the explicit numeric
cardinality recurrence, or a comparison of tight runtimes, is not asserted.
-/
import TreeCalculus.GatSearchClosedSizedProg

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gsc14Acc_eq (Ax kN s t : Tree) : gpwAccB Ax kN t s = gpwAccept Ax (gpwVal kN) s t := by
  apply Bool.eq_iff_iff.mpr
  rw [gpwAccB_iff]
  constructor
  · rintro ⟨c,hr,hc⟩
    simp [gpwAccept,gpwChk_of_R hr,hc]
  · intro ha
    cases hchk : gpwChk Ax .leaf t with
    | none => simp [gpwAccept,hchk] at ha
    | some p =>
      obtain ⟨s',c⟩ := p
      simp only [gpwAccept,hchk,Bool.and_eq_true,decide_eq_true_eq] at ha
      obtain ⟨rfl,hc⟩ := ha
      exact ⟨c,gpwChk_iff.1 hchk,hc⟩

def gsc14SizedSearchT : Tree := Tree.fxEntry gsc14SizedProgram 24

def gsc14SizedQuery (Ax kN : Tree) (k : Nat) (s : Tree) : Tree :=
  .fork Ax (.fork kN (.fork (Tree.num k) s))

def gsc14SizedSearchBound (A Z k : Nat) : Nat :=
  437*(gsc14SizedAllCost k+gsuAnyCost (gsc14AcceptBound A Z k) (gsc14AllCount k)+1000)+18

theorem gsc14SizedSearch_run (Ax kN s : Tree) (k : Nat) (hk : gpwVal kN=k) :
    Tree.gcRunLe gsc14SizedProgram [gsc14SizedQuery Ax kN k s] gsc14SizedSearchF
      (gtBool (gpwSearch Ax k s))
      (gsc14SizedAllCost k+gsuAnyCost (gsc14AcceptBound Ax.size kN.size k) (gsc14AllCount k)+1000) := by
  have ia := gsc14SizedAll_run k
  have ih := gsc14Lift (gsuAny_cost Ax kN s (gsc14AcceptBound Ax.size kN.size k)
    (gsc14SizedAll k) (by
      intro t ht
      exact gsc14Accept_bound Ax kN t s _ _ (Nat.le_refl _) ((gsc14SizedAll_mem k t).1 ht)))
  rw [gsc14All_length] at ih
  have he : (gsc14SizedAll k).any (fun t => gpwAccB Ax kN t s) = gpwSearch Ax k s := by
    simp only [gsc14Acc_eq,hk]
    exact gsc14Sized_answer Ax k s
  rw [he] at ih
  unfold gsc14SizedQuery
  gc_run

theorem gsc14SizedSearch_tree (Ax kN s : Tree) (k : Nat) (hk : gpwVal kN=k) :
    ∃ m, Tree.EvalC gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) (gtBool (gpwSearch Ax k s)) m ∧
      m ≤ gsc14SizedSearchBound Ax.size kN.size k := by
  obtain ⟨j,w,hc,hj⟩ := (gsc14SizedSearch_run Ax kN s k hk).toRunC
  have hw := (Tree.gcRunC_le (P := gsc14SizedProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsc14Sized_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := gsc14SizedProgram) (f := 24) (body := gsc14SizedSearchF) rfl hc
  refine ⟨_,he,?_⟩
  have hm := Nat.mul_le_mul_left 437 hj
  simp only [gsc14SizedSearchBound]
  omega

theorem gsc14SizedSearch_cost {Ax kN s r : Tree} {k m : Nat} (hk : gpwVal kN=k)
    (h : Tree.EvalC gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) r m) :
    m ≤ gsc14SizedSearchBound Ax.size kN.size k := by
  obtain ⟨j,hj,hb⟩ := gsc14SizedSearch_tree Ax kN s k hk
  obtain ⟨_,hm⟩ := Tree.EvalC.det h hj
  omega

theorem gsc14SizedSearch_tt {Ax kN s : Tree} {k : Nat} (hk : gpwVal kN=k) :
    Tree.Eval gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) Tree.tt ↔ gpwPrv Ax k s := by
  obtain ⟨m,hm,_⟩ := gsc14SizedSearch_tree Ax kN s k hk
  constructor
  · intro h
    have he := Tree.Eval.det h hm.eval
    have hb : gpwSearch Ax k s=true := by
      cases hq : gpwSearch Ax k s with
      | false => rw [hq] at he; cases he
      | true => rfl
    exact gpwSearch_iff.1 hb
  · intro hp
    have hb := gpwSearch_iff.2 hp
    simpa only [hb,gtBool,Tree.tt,Tree.ff] using hm.eval

theorem gsc14SizedSearch_ff {Ax kN s : Tree} {k : Nat} (hk : gpwVal kN=k) :
    Tree.Eval gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) Tree.ff ↔ ¬ gpwPrv Ax k s := by
  obtain ⟨m,hm,_⟩ := gsc14SizedSearch_tree Ax kN s k hk
  constructor
  · intro h hp
    have ht := (gsc14SizedSearch_tt hk).2 hp
    have he := Tree.Eval.det h ht
    cases he
  · intro hp
    have hb : gpwSearch Ax k s=false := by
      cases hq : gpwSearch Ax k s with
      | false => rfl
      | true => exact False.elim (hp (gpwSearch_iff.1 hq))
    simpa only [hb,gtBool,Tree.tt,Tree.ff] using hm.eval

theorem gsc14SizedSearch_equiv {Ax kN s : Tree} {k : Nat} (hk : gpwVal kN=k) :
    (Tree.Eval gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) Tree.tt ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.tt) ∧
    (Tree.Eval gsc14SizedSearchT (gsc14SizedQuery Ax kN k s) Tree.ff ↔
      Tree.Eval gpwSearchT (.fork Ax (.fork kN s)) Tree.ff) := by
  constructor
  · rw [gsc14SizedSearch_tt hk,gpwSearchT_tt,hk]
  · rw [gsc14SizedSearch_ff hk,gpwSearchT_ff,hk]

theorem gsc14SizedSearch_example :
    Tree.Eval gsc14SizedSearchT (gsc14SizedQuery .leaf (gpwN 0) 0 .leaf) Tree.ff := by
  apply (gsc14SizedSearch_ff (gpwVal_N 0)).2
  rintro ⟨t,c,ht,hc⟩
  have hs := gpwR_size ht rfl
  have hp := gsc14Size_pos t
  omega

/-- A nonempty exact-size search accepts the concrete size-five K proof. -/
theorem gsc14SizedSearch_positive_example :
    Tree.Eval gsc14SizedSearchT (gsc14SizedQuery .leaf (gpwN 5) 5
      (gpwImp .leaf (gpwImp .leaf .leaf))) Tree.tt := by
  apply (gsc14SizedSearch_tt (gpwVal_N 5)).2
  exact ⟨gpwPK .leaf .leaf,5,GpwChkR.k .leaf .leaf .leaf,by omega⟩

end Gat
end TreeCalculus
