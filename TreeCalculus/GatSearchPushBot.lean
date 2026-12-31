/-
# A literal intensional FairBot using the incremental controller

The adapter converts the original binary grade input with a paid predecessor
loop, runs the closed incremental controller, and returns its Boolean answer.
The new axiom source and agent name this actual search code. The query theorem
therefore contains the new agent's own literal code, not the old agent's code.
Soundness and paid behavior are derived afresh for this source.

Not proved here: equivalence to an old agent (whose queries have different
code), improved cooperation, persistent agent state between opponent calls,
all arena budgets, theory migration, or a physical-machine refinement.
Source-only extension until separately granted remote validation.
-/
import TreeCalculus.GatSearchPushController
import TreeCalculus.GatSearchClosedSizedBinary
import TreeCalculus.GatArenaBots

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def gspUnaryF : Tree.FO :=
  .case (.call 4 (.var 0)) (.stem (.call 33 (.call 12 (.var 0)))) .leaf .leaf

def gspSearchBoolF : Tree.FO :=
  .case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.stem .leaf) .leaf)

def gspSearchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 34 (.call 32 (.fork (.call 33 (.var 1)) (.fork (.var 3) (.var 0))))))

def gspSearchProgram : List Tree.FO := gspProgram ++ [gspUnaryF,gspSearchBoolF,gspSearchF]

theorem gspSearchLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gspProgram env e r k) : Tree.gcRunLe gspSearchProgram env e r k := by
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
    exact .call ia (by unfold gspSearchProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

theorem gspUnary_run : ∀ (k : Nat) (kN : Tree) (Z : Nat), gpwVal kN=k → kN.size≤Z →
    Tree.gcRunLe gspSearchProgram [kN] gspUnaryF (Tree.num k) (gsc14UnaryCost k Z)
  | 0,kN,Z,hv,hz => by
    have iz := gspSearchLift (gspLift (r15SearchLift (gsuZero_cost kN)))
    have he : gpwZeroB kN=true := by rw [gpwZeroB_eq]; exact decide_eq_true hv
    rw [he] at iz
    have iz' := Tree.gcRunLe.weaken iz (show 100*(Tree.gcSz kN+1)≤100*(Z+1) by rw [gsc14Sz]; omega)
    simp only [Tree.num,gsc14UnaryCost]
    gc_run
  | k+1,kN,Z,hv,hz => by
    have iz := gspSearchLift (gspLift (r15SearchLift (gsuZero_cost kN)))
    have he : gpwZeroB kN=false := by rw [gpwZeroB_eq]; exact decide_eq_false (by omega)
    rw [he] at iz
    have iz' := Tree.gcRunLe.weaken iz (show 100*(Tree.gcSz kN+1)≤100*(Z+1) by rw [gsc14Sz]; omega)
    have id := gspSearchLift (gspLift (r15SearchLift (gsuDec_cost kN)))
    have hd := gsc14Dec_cost kN
    have hp := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by omega : 0<4) hz)
    have id' := Tree.gcRunLe.weaken id (show gsuDecCost kN≤10000*4^Z by omega)
    have hsz := gsc14Dec_size kN
    have ih := gspUnary_run k (gpwDec kN) (Z+1) (by rw [gpwDec_val,hv]; omega) (by omega)
    simp only [Tree.num,gsc14UnaryCost]
    gc_run

theorem gspSearchBool_run (n : Nat) (w : Option Tree) :
    Tree.gcRunLe gspSearchProgram [r15SearchControllerOutput (n,w)] gspSearchBoolF
      (gtBool w.isSome) 1000 := by
  cases w <;> simp only [r15SearchControllerOutput,gtOpt,id] <;> gc_run

theorem gspSpec_bool (Ax s : Tree) (n : Nat) :
    (gspSpec Ax s 0 n).2.isSome=gpwSearch Ax n s := by
  have he := gspSpec_exhaustion Ax s n 0 (gspBefore_zero Ax s)
  simp only [Nat.zero_add] at he
  cases hb : gpwSearch Ax n s with
  | false =>
    have hn : ¬gpwPrv Ax n s := by
      intro hp
      have ht := gpwSearch_iff.2 hp
      rw [hb] at ht
      cases ht
    rw [he.2 hn]
    rfl
  | true =>
    cases hw : (gspSpec Ax s 0 n).2 with
    | none => exact False.elim ((he.1 hw) (gpwSearch_iff.1 hb))
    | some t => rfl

def gspSearchBudget (Ax kN s : Tree) : Nat :=
  gsc14UnaryCost (gpwVal kN) kN.size+gspBudget Ax s (gpwVal kN)+2000

theorem gspSearch_run (Ax kN s : Tree) :
    Tree.gcRunLe gspSearchProgram [.fork Ax (.fork kN s)] gspSearchF
      (gtBool (gpwSearch Ax (gpwVal kN) s)) (gspSearchBudget Ax kN s) := by
  have iu := gspUnary_run (gpwVal kN) kN kN.size rfl (Nat.le_refl _)
  have ic := gspSearchLift (gspEntry_run Ax s (gpwVal kN))
  have ib := gspSearchBool_run (gspSpec Ax s 0 (gpwVal kN)).1 (gspSpec Ax s 0 (gpwVal kN)).2
  rw [gspSpec_bool] at ib
  simp only [gspSearchBudget]
  gc_run

theorem gspSearchProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspSearchProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspSearchProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspSearchT : Tree := Tree.fxEntry gspSearchProgram 35

theorem gspSearch_tree (Ax kN s : Tree) : ∃ m,
    Tree.EvalC gspSearchT (.fork Ax (.fork kN s)) (gtBool (gpwSearch Ax (gpwVal kN) s)) m ∧
      m ≤ 437*gspSearchBudget Ax kN s+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspSearch_run Ax kN s).toRunC
  have hw := (Tree.gcRunC_le (P := gspSearchProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspSearchProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspSearchProgram) (f := 35) (body := gspSearchF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspSearch_tt {Ax kN s : Tree} :
    Tree.Eval gspSearchT (.fork Ax (.fork kN s)) Tree.tt ↔ gpwPrv Ax (gpwVal kN) s := by
  obtain ⟨m,hm,_⟩ := gspSearch_tree Ax kN s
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

def gspBotAx : Tree := gfbAxOf gspSearchT
def gspFairBot (k : Nat) : Tree := gfbFOf gspSearchT gspBotAx k

/-- The actual query contains the actual new agent's literal self-code. -/
theorem gspFairBot_query (k : Nat) (Y : Tree) :
    Tree.EvalC (gfbQ gspSearchT gspBotAx k) Y
      (gfbQuery gspBotAx k (gpwEv Y (gspFairBot k) Tree.tt)) (gfbNQ gspSearchT gspBotAx k) :=
  gfbQ_run gspSearchT gspBotAx k Y

theorem gspFairBot_eval_iff (k : Nat) (Y r : Tree) :
    Tree.Eval (gspFairBot k) Y r ↔
      Tree.Eval gspSearchT (gfbQuery gspBotAx k (gpwEv Y (gspFairBot k) Tree.tt)) r := by
  have hq := (gspFairBot_query k Y).eval
  constructor
  · intro h
    obtain ⟨q,h1,h2⟩ := gfbComp_inv h
    have he := Tree.Eval.det h1 hq
    subst q
    exact h2
  · intro h
    exact gfbComp_eval hq h

theorem gspFairBot_coop_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gspFairBot k) Y Tree.tt ↔ gpwPrv gspBotAx k (gpwEv Y (gspFairBot k) Tree.tt) := by
  rw [gspFairBot_eval_iff]
  simpa only [gfbQuery,gpwVal_N] using
    (gspSearch_tt (Ax := gspBotAx) (kN := gpwN k) (s := gpwEv Y (gspFairBot k) Tree.tt))

theorem gspBotR1_true (A kN s : Tree) : gpwTrue A (gfbR1 gspSearchT A kN s) := by
  show gpwTrue A (gpwQ kN s) → gpwTrue A (gpwEv gspSearchT (.fork A (.fork kN s)) Tree.tt)
  intro h
  show ∃ n, Tree.ap n gspSearchT (.fork A (.fork kN s))=some Tree.tt
  exact Tree.eval_iff_ap.1 (gspSearch_tt.2 (gpwQ_true.1 h))

theorem gspBotAx_true : GpwAxTrue gspBotAx := by
  intro n Y s h
  have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (gfbAx_eval gspSearchT Y)
  subst s
  cases Y with
  | leaf => exact fun x => x
  | stem u => exact gspBotR1_true gspBotAx (gfbFst u) (gfbSnd u)
  | fork u v =>
    exact gfbR2_true gspBotAx (gfbFst u) (gfbSnd u) (gfbFst v)
      (gfbFst (gfbSnd v)) (gfbFst (gfbSnd (gfbSnd v))) (gfbSnd (gfbSnd (gfbSnd v)))

theorem gspFairBot_unexploitable (k : Nat) (Y : Tree)
    (h : Tree.Eval (gspFairBot k) Y Tree.tt) : Tree.Eval Y (gspFairBot k) Tree.tt := by
  have hp := (gspFairBot_coop_iff k Y).1 h
  have ht := gpwSound_prv gspBotAx_true hp
  exact Tree.eval_iff_ap.2 ht

def gspFairBotBudget (k : Nat) (Y : Tree) : Nat :=
  gfbNQ gspSearchT gspBotAx k+
    437*gspSearchBudget gspBotAx (gpwN k) (gpwEv Y (gspFairBot k) Tree.tt)+20

/-- Paid behavior of this named intensional code on its own literal query. -/
theorem gspFairBot_tree (k : Nat) (Y : Tree) : ∃ m,
    Tree.EvalC (gspFairBot k) Y
      (gtBool (gpwSearch gspBotAx k (gpwEv Y (gspFairBot k) Tree.tt))) m ∧
      m ≤ gspFairBotBudget k Y := by
  have hq := gspFairBot_query k Y
  obtain ⟨j,hs,hb⟩ := gspSearch_tree gspBotAx (gpwN k) (gpwEv Y (gspFairBot k) Tree.tt)
  simp only [gpwVal_N] at hs
  have ht : Tree.EvalC (gspFairBot k) Y
      (gtBool (gpwSearch gspBotAx k (gpwEv Y (gspFairBot k) Tree.tt)))
      (1+gfbNQ gspSearchT gspBotAx k+j+1) := .s (.k _ _) hq hs
  exact ⟨_,ht,by unfold gspFairBotBudget; omega⟩

end Gat
end TreeCalculus
