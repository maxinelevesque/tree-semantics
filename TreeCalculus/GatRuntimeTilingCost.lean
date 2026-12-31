/-
# Separate execution bounds for the new checker, search and runtime chain

**`r14TilingSearch_cost`** bounds every counted new search run by an explicit
recurrence including old-seed checking, endpoint construction/equality,
binary-budget conversion, direct size generation and all candidate checks.
**`r14RuntimeChain_cost`** adds that search cost at each adopted hop, the
actual child runtime and 46 wrapper/dispatch steps. The bounds deliberately
retain intermediate syntax and the exact generated candidate list.

Not proved here. No polynomial runtime in stored certificate size, tight
size-only simplification, caching, or runtime comparison with old `gtiAg`
is claimed. Repeated searches and repeated child calls are charged again.
-/
import TreeCalculus.GatRuntimeTilingChain

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem r14TilingOldCost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe r14TilingProg env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r14TilingOld_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

theorem r14TilingSizedCost {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gsc14BinaryProgram env e r k) : Tree.gcRunLe r14TilingProg env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r14TilingProg_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

theorem r14TilingQuoteCost (env : List Tree) : ∀ t,
    Tree.gcRunLe r14TilingProg env (Tree.quoteFO t) t t.size
  | .leaf => .leaf
  | .stem t => .stem (r14TilingQuoteCost env t)
  | .fork a b => .fork (r14TilingQuoteCost env a) (r14TilingQuoteCost env b)

def r14TilingBuildCost : Nat :=
  10000*(gtiI.size+Tree.fstT.size+Tree.sndT.size+1)

theorem r14TilingBuild_cost (S G d kN : Tree) :
    Tree.gcRunLe r14TilingProg [.fork S (.fork G (.fork d kN))]
      r14TilingAgF (r14TilingAgOf S G d kN) r14TilingBuildCost := by
  unfold r14TilingAgF r14TilingAgOf r14TilingQ r14TilingPairT gfbComp gtiSel
  refine Tree.gcRunLe.weaken (by repeat first | exact r14TilingQuoteCost _ _ | gc_step) ?_
  unfold r14TilingBuildCost
  omega

/-- Intermediate-dependent previous-slot reconstruction cost. -/
def r14TilingNextCost : Tree → Nat
  | .stem (.fork jN (.fork _ (.fork _ _))) =>
      100*(jN.size+1)+r14TilingBuildCost+1000
  | _ => 1000

theorem r14TilingNext_cost (S d r : Tree) :
    Tree.gcRunLe r14TilingProg [.fork S (.fork d r)] r14TilingNextF
      (r14TilingNext S d r) (r14TilingNextCost r) := by
  cases r with
  | leaf => unfold r14TilingNext r14TilingNextF r14TilingNextCost; gc_run
  | fork a b => unfold r14TilingNext r14TilingNextF r14TilingNextCost; gc_run
  | stem u =>
    rcases u with _ | _ | ⟨jN,_ | _ | ⟨G,_ | _ | ⟨B,x⟩⟩⟩
    all_goals first
      | (have ii := r14TilingOldCost (gsuInc_cost jN)
         have ia := r14TilingBuild_cost S G d jN
         simp only [gsc14Sz] at ii
         unfold r14TilingNext r14TilingNextF r14TilingState r14TilingNextCost
         gc_run)
      | (unfold r14TilingNext r14TilingNextF r14TilingNextCost; gc_run)

def r14TilingSeedCost (t : Tree) : Nat :=
  match t with
  | .fork _ (.fork _ (.fork _ p)) =>
      gsc14AcceptBound gpbAx.size (gpwSizeB p).size p.size+
      gsuSizeBCost p+gsuSizeBCost t+gpbAx.size+1000
  | _ => 1000

/-- The fully framed seed case exposes its arithmetic bound before tactics. -/
theorem r14TilingSeed_cost_valid (G B x p : Tree) :
    Tree.gcRunLe r14TilingProg [.fork G (.fork B (.fork x p))] r14TilingSeedF
      (r14TilingSeedOut (.fork G (.fork B (.fork x p))))
      (gsc14AcceptBound gpbAx.size (gpwSizeB p).size p.size+
        gsuSizeBCost p+gsuSizeBCost (.fork G (.fork B (.fork x p)))+gpbAx.size+1000) := by
  have ia := r14TilingOldCost (gsc14Accept_bound gpbAx (gpwSizeB p) p (gtiSafe G B x)
    _ _ (Nat.le_refl _) (Nat.le_refl _))
  have ip := r14TilingOldCost (gsuSizeB_cost p)
  have iz := r14TilingOldCost (gsuSizeB_cost (.fork G (.fork B (.fork x p))))
  cases hb : r14TilingSeedB G B x p
  · simp only [r14TilingSeedOut,hb,Bool.false_eq_true,ite_false]
    change Tree.gcRunLe r14TilingProg _ gpwAccF (gtBool (r14TilingSeedB G B x p)) _ at ia
    rw [hb] at ia
    unfold r14TilingSeedF gtiSafe gpwEv gfbComp at *
    refine Tree.gcRunLe.weaken (by repeat first | exact r14TilingQuoteCost _ _ | gc_step) ?_
    omega
  · simp only [r14TilingSeedOut,hb,ite_true]
    change Tree.gcRunLe r14TilingProg _ gpwAccF (gtBool (r14TilingSeedB G B x p)) _ at ia
    rw [hb] at ia
    unfold r14TilingSeedF r14TilingState gtiSafe gpwEv gfbComp at *
    refine Tree.gcRunLe.weaken (by repeat first | exact r14TilingQuoteCost _ _ | gc_step) ?_
    omega

theorem r14TilingSeed_cost (t : Tree) :
    Tree.gcRunLe r14TilingProg [t] r14TilingSeedF (r14TilingSeedOut t) (r14TilingSeedCost t) := by
  rcases t with _ | _ | ⟨G,_ | _ | ⟨B,_ | _ | ⟨x,p⟩⟩⟩
  all_goals first
    | exact r14TilingSeed_cost_valid G B x p
    | (unfold r14TilingSeedOut r14TilingSeedF r14TilingSeedCost; gc_run)

/-- Structural cost recurrence includes every seed check and reconstructed parent. -/
def r14TilingChkCost (S d : Tree) : Tree → Nat
  | .leaf => 1000
  | .stem t => r14TilingChkCost S d t+r14TilingNextCost (r14TilingChk S d t)+1000
  | .fork a b => r14TilingSeedCost (.fork a b)+1000

theorem r14TilingChk_cost (S d : Tree) : ∀ t,
    Tree.gcRunLe r14TilingProg [.fork S (.fork d t)] r14TilingChkF
      (r14TilingChk S d t) (r14TilingChkCost S d t)
  | .leaf => by unfold r14TilingChk r14TilingChkF r14TilingChkCost; gc_run
  | .stem t => by
    have ic := r14TilingChk_cost S d t
    have inext := r14TilingNext_cost S d (r14TilingChk S d t)
    unfold r14TilingChk r14TilingChkF r14TilingChkCost
    gc_run
  | .fork a b => by
    have iseed := r14TilingSeed_cost (.fork a b)
    unfold r14TilingChk r14TilingChkF r14TilingChkCost
    gc_run

def r14TilingAccCost (S d kN t : Tree) : Nat :=
  r14TilingChkCost S d t+
    match r14TilingChk S d t with
    | .stem (.fork jN (.fork G (.fork B x))) =>
        40*(.fork G (.fork B x) : Tree).size+gsuLLCost jN kN+1000
    | _ => 1000

theorem r14TilingAcc_cost (S d kN target t : Tree) :
    Tree.gcRunLe r14TilingProg [.fork S (.fork d (.fork kN (.fork target t)))]
      r14TilingAccF (gtBool (r14TilingAccB S d kN target t)) (r14TilingAccCost S d kN t) := by
  have ic := r14TilingChk_cost S d t
  rcases r14TilingChk_shape S d t with he | ⟨jN,G,B,x,he⟩
  · rw [he] at ic
    simp only [r14TilingAccB,he,r14TilingAccCost]
    unfold r14TilingAccF
    gc_run
  · rw [he] at ic
    have ie := r14TilingOldCost (gsc14Eq_first (.fork G (.fork B x)) target)
    have il := r14TilingOldCost (gsuLL_cost jN kN).1
    simp only [gsc14Sz] at ie
    simp only [r14TilingAccCost,he,r14TilingState]
    by_cases heq : .fork G (.fork B x) = target
    · rw [decide_eq_true heq] at ie
      simp only [r14TilingAccB,he,r14TilingState,decide_eq_true heq,Bool.true_and]
      unfold r14TilingAccF r14TilingState at *
      refine Tree.gcRunLe.weaken (by repeat gc_step) ?_
      change _ ≤ r14TilingChkCost S d t+
        (40*(Tree.fork G (Tree.fork B x)).size+gsuLLCost jN kN+1000)
      omega
    · rw [decide_eq_false heq] at ie
      simp only [r14TilingAccB,he,r14TilingState,decide_eq_false heq,Bool.false_and]
      unfold r14TilingAccF r14TilingState at *
      refine Tree.gcRunLe.weaken (by repeat gc_step) ?_
      change _ ≤ r14TilingChkCost S d t+
        (40*(Tree.fork G (Tree.fork B x)).size+gsuLLCost jN kN+1000)
      omega

/-- Every enumerated candidate is charged, even after an earlier successful one. -/
def r14TilingAnyCost (S d kN : Tree) : List Tree → Nat
  | [] => 1000
  | t::ts => r14TilingAccCost S d kN t+r14TilingAnyCost S d kN ts+1000

theorem r14TilingAny_cost (S d kN target : Tree) : ∀ ts : List Tree,
    Tree.gcRunLe r14TilingProg [.fork S (.fork d (.fork kN (.fork target (Tree.encEnv ts))))]
      r14TilingAnyF (gtBool (ts.any (r14TilingAccB S d kN target))) (r14TilingAnyCost S d kN ts)
  | [] => by unfold Tree.encEnv List.any r14TilingAnyF r14TilingAnyCost; gc_run
  | t::ts => by
    have ia := r14TilingAcc_cost S d kN target t
    have ih := r14TilingAny_cost S d kN target ts
    cases hb : r14TilingAccB S d kN target t
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.false_or,r14TilingAnyCost]
      unfold r14TilingAnyF Tree.encEnv
      gc_run
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.true_or,r14TilingAnyCost]
      unfold r14TilingAnyF Tree.encEnv
      gc_run

def r14TilingSearchFOCost (S d kN : Tree) : Nat :=
  gsc14UnaryCost (gpwVal kN) kN.size+gsc14SizedAllCost (gpwVal kN)+
    r14TilingAnyCost S d kN (gsc14SizedAll (gpwVal kN))+1000

theorem r14TilingSearch_costFO (S G d kN z : Tree) :
    Tree.gcRunLe r14TilingProg [.fork S (r14TilingQuery G d kN z)] r14TilingSearchF
      (gtBool (r14TilingSearchB S G d kN z)) (r14TilingSearchFOCost S d kN) := by
  have iu := r14TilingSizedCost (gsc14Unary_run (gpwVal kN) kN kN.size rfl (Nat.le_refl _))
  have ig := r14TilingSizedCost (gsc14BinaryLift (gsc14SizedAll_run (gpwVal kN)))
  have ia := r14TilingAny_cost S d kN (.fork G z) (gsc14SizedAll (gpwVal kN))
  unfold r14TilingQuery r14TilingSearchB r14TilingSearchF r14TilingSearchFOCost
  gc_run

theorem r14TilingProg_vars : ∀ (f : Nat) (body : Tree.FO),
    r14TilingProg[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : r14TilingProg.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def r14TilingWrapCost : Nat :=
  gfbAbsCost r14TilingBody+Tree.Expr.overhead (Tree.Expr.abs r14TilingBody)+
    Tree.Expr.overhead r14TilingBody+9

def r14TilingSearchBound (d kN : Tree) : Nat :=
  437*r14TilingSearchFOCost r14TilingSearchT d kN+18+r14TilingWrapCost

/-- Counted wrapper construction, including quotation of the actual final search. -/
theorem r14TilingFixedC {q r : Tree} {m : Nat}
    (h : Tree.EvalC r14TilingCoreT (.fork r14TilingSearchT q) r m) :
    Tree.EvalC r14TilingSearchT q r (m+r14TilingWrapCost) := by
  have h1 := Tree.Expr.lam_cost (v := q) (gfbAbs_cost (Tree.Expr.ext gfbE0 q) r14TilingBody)
  have harg := gpvMkF_ev
    (gfbSelfE_ev (Tree.Expr.EvC.var (ρ := Tree.Expr.ext (Tree.Expr.ext gfbE0 q) r14TilingW) none))
    (Tree.Expr.EvC.var (some none))
  have h2 := Tree.Expr.lam_cost (Tree.Expr.EvC.app (Tree.Expr.EvC.const r14TilingCoreT) harg h)
  exact (gfbSelf_run h1 h2).cast (by unfold r14TilingWrapCost r14TilingBody; omega)

theorem r14TilingSearch_tree (G d kN z : Tree) : ∃ m,
    Tree.EvalC r14TilingSearchT (r14TilingQuery G d kN z)
      (gtBool (r14TilingSearchB r14TilingSearchT G d kN z)) m ∧
    m≤r14TilingSearchBound d kN := by
  obtain ⟨j,w,hc,hj⟩ := (r14TilingSearch_costFO r14TilingSearchT G d kN z).toRunC
  have hw := (Tree.gcRunC_le (P := r14TilingProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r14TilingProg_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r14TilingProg) (f := 33) (body := r14TilingSearchF) rfl hc
  have hf := r14TilingFixedC he
  refine ⟨_,hf,?_⟩
  have hm := Nat.mul_le_mul_left 437 hj
  unfold r14TilingSearchBound
  omega

/-- A concrete arithmetic/structural recurrence bounds every actual new search run. -/
theorem r14TilingSearch_cost {G d kN z r : Tree} {m : Nat}
    (h : Tree.EvalC r14TilingSearchT (r14TilingQuery G d kN z) r m) :
    m≤r14TilingSearchBound d kN := by
  obtain ⟨j,hj,hb⟩ := r14TilingSearch_tree G d kN z
  have hm := (Tree.EvalC.det h hj).2
  omega

theorem r14TilingCompC {h g z a r : Tree} {m n : Nat}
    (hg : Tree.EvalC g z a m) (hh : Tree.EvalC h a r n) :
    Tree.EvalC (gfbComp h g) z r (m+n+2) :=
  (Tree.EvalC.s (Tree.EvalC.k h z) hg hh).cast (by omega)

/-- Exact nonsearch/nonchild overhead on a successful pair-input adoption. -/
theorem r14TilingAg_accC {G d kN B x r : Tree} {m n : Nat}
    (hs : Tree.EvalC r14TilingSearchT (r14TilingQuery G d kN (.fork B x)) Tree.tt m)
    (hr : Tree.EvalC B x r n) :
    Tree.EvalC (r14TilingAg G d kN) (.fork B x) r (m+n+46) := by
  have hc := r14TilingCompC (r14TilingCompC (r14TilingQ_run G d kN (.fork B x)) hs) (gtiSel_tt d)
  have hi := Tree.EvalC.s hc (gfbFst_run (.fork B x)) (gtiI_run B)
  exact (Tree.EvalC.s hi (gfbSnd_run (.fork B x)) hr).cast (by
    simp only [gfbFstC,gfbSndC]; omega)

/-- Search is paid afresh at every hop; the seed execution is charged separately. -/
def r14RuntimeCost (d seed : Tree) (base : Nat) : Nat → Nat
  | 0 => base
  | n+1 => r14RuntimeCost d seed base n+
      r14TilingSearchBound d (r14RuntimeGrade seed n)+46

theorem r14RuntimeChain_cost {G d B x p r : Tree} {base : Nat}
    (hs : r14TilingSeedB G B x p = true) (hr : Tree.EvalC B x r base) (n : Nat) :
    ∃ m, Tree.EvalC
      (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
      (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2 r m ∧
      m≤r14RuntimeCost d (r14TilingSeed G B x p) base n := by
  induction n with
  | zero => exact ⟨base,hr,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨j,hj,hb⟩ := ih
    obtain ⟨k,hk⟩ := (r14RuntimeChain_search hs n).cost
    have hsbound := r14TilingSearch_cost hk
    have hrun := r14TilingAg_accC hk hj
    exact ⟨_,hrun,by simp only [r14RuntimeCost]; omega⟩

/-- Separately costed expansion into an old safety proof. The price includes
actual chain runtime and the expanded endpoint; no shared-grade inclusion
is asserted. -/
theorem r14RuntimeChain_oldBridge {G d B x p r : Tree} {base goalCost : Nat}
    (hs : r14TilingSeedB G B x p = true) (hr : Tree.EvalC B x r base)
    (hg : Tree.EvalC G r Tree.tt goalCost) (n : Nat) :
    gpwPrv gpbAx
      (r14RuntimeCost d (r14TilingSeed G B x p) base n+goalCost+
        (gfbComp G (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1).size+
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2.size+10)
      (gtiSafe G
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).1
        (r14RuntimeEndpoint G d (r14TilingSeed G B x p) B x n).2) := by
  obtain ⟨m,hm,hb⟩ := r14RuntimeChain_cost hs hr n
  have hc := r14TilingCompC hm hg
  exact gpwPrv_mono (by omega) (gpwPrv_run hc)

end Gat
end TreeCalculus
