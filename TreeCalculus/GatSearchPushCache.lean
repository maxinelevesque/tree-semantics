/-
# Internally populated checker-result caches across different queries

Entries retain the literal native `gpwChkT Ax .leaf p` result (rejection or
conclusion/grade). Population calls the original checker, once per candidate.
Later queries call only equality and grade comparison, retaining the exact Ax,
bound and cache returned by construction. Completeness requires the query's
grade to be at most the stored bound. Every construction and lookup below has
an actual counted execution; target comparison is explicitly charged.

Not proved here: arbitrary external cache authentication, reuse after a theory
change, suspension inside checking, physical sharing/allocation, or strategic
agent equivalence. These new sources are uncompiled until separately granted.
-/
import TreeCalculus.GatSearchPushController

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gspCache (Ax : Tree) (ts : List Tree) : List (Tree × Tree) :=
  ts.map (fun p => (p,gpwChkT Ax .leaf p))

def gspCacheEncode (cs : List (Tree × Tree)) : Tree :=
  Tree.encEnv (cs.map (fun pr => Tree.fork pr.1 pr.2))

def gspCachedAccept (kN s : Tree) : Tree → Bool
  | .stem (.fork q grade) => decide (q=s) && (gpwLL grade kN).1
  | _ => false

theorem gspCachedAccept_checked (Ax kN s p : Tree) :
    gspCachedAccept kN s (gpwChkT Ax .leaf p)=gpwAccB Ax kN p s := rfl

def gspCacheFirst (kN s : Tree) : List (Tree × Tree) → Option Tree
  | [] => none
  | (p,r)::cs => if gspCachedAccept kN s r then some p else gspCacheFirst kN s cs

theorem gspCacheFirst_checked (Ax kN s : Tree) (ts : List Tree) :
    gspCacheFirst kN s (gspCache Ax ts) =
      r15SearchFirst (fun p => gpwAccB Ax kN p s) ts := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    simp only [gspCache] at ih
    simp only [gspCache,List.map_cons,gspCacheFirst,r15SearchFirst,gspCachedAccept_checked,ih]

/-- Stored results have native meaning under the exact environment that built them. -/
theorem gspCache_entry (Ax : Tree) (ts : List Tree) (p r : Tree)
    (h : (p,r) ∈ gspCache Ax ts) :
    p ∈ ts ∧ r=gpwChkT Ax .leaf p ∧ gpwRelO (gpwChk Ax .leaf p) r := by
  obtain ⟨t,ht,he⟩ := List.mem_map.1 h
  have hp : t=p := (Prod.mk.inj he).1
  subst t
  have hr : gpwChkT Ax .leaf p=r := (Prod.mk.inj he).2
  exact ⟨ht,hr.symm,by rw [← hr]; exact gpwChkT_rel Ax .leaf p⟩

theorem gspCacheFirst_sound (Ax kN s : Tree) (ts : List Tree) (p : Tree)
    (h : gspCacheFirst kN s (gspCache Ax ts)=some p) :
    p ∈ ts ∧ GpwChkR Ax .leaf p s p.size ∧ p.size ≤ gpwVal kN := by
  rw [gspCacheFirst_checked] at h
  obtain ⟨pre,post,he,_,ha⟩ := (r15SearchFirst_some _ _ _).1 h
  obtain ⟨c,hc,hk⟩ := gpwAccB_iff.1 ha
  have hs := gpwR_size hc rfl
  exact ⟨by rw [he]; simp,by simpa only [hs] using hc,by omega⟩

theorem gspCacheFirst_complete (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN ≤ n) :
    (gspCacheFirst kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n)))).isSome=true ↔
      gpwPrv Ax (gpwVal kN) s := by
  rw [gspCacheFirst_checked,r15SearchFirst_any]
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := List.any_eq_true.1 h
    obtain ⟨c,hc,hb⟩ := gpwAccB_iff.1 hp
    exact ⟨p,c,hc,hb⟩
  · rintro ⟨p,c,hc,hb⟩
    refine List.any_eq_true.2 ⟨p,(r15SearchCandidates_mem n p).2 ?_,gpwAccB_iff.2 ⟨c,hc,hb⟩⟩
    have hs := gpwR_size hc rfl
    omega

theorem gspCache_append (Ax : Tree) (xs ys : List Tree) :
    gspCache Ax (xs++ys)=gspCache Ax xs++gspCache Ax ys := by
  simp only [gspCache,List.map_append]

def gspCachePopulateF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (.fork (.var 1) (.call 10 (.fork (.var 3) (.fork .leaf (.var 1)))))
        (.call 33 (.fork (.var 3) (.var 0)))))

def gspCacheAcceptF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.call 0 (.fork (.var 1) (.var 4))) .leaf
            (.call 5 (.fork (.var 1) (.var 7))) .leaf)) .leaf))

def gspCacheFirstF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.call 34 (.fork (.var 7) (.fork (.var 5) (.var 0))))
            (.call 35 (.fork (.var 7) (.fork (.var 5) (.var 2))))
            (.stem (.var 2)) .leaf))))

def gspCacheBuildF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 25 (.fork (.var 0) (.fork .leaf (.fork .leaf .leaf)))) .leaf .leaf
      (.fork (.var 3) (.fork (.var 1)
        (.call 33 (.fork (.var 3) (.call 26 (.var 0)))))))

/-- The caller supplies a new grade and target, but cannot change Ax through
this request. The exact internally returned state is returned again. -/
def gspCacheAskF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf .leaf
          (.fork (.var 4) (.call 35 (.fork (.var 7) (.fork (.var 5) (.var 0))))))))

def gspCacheProgram : List Tree.FO := gspProgram ++
  [gspCachePopulateF,gspCacheAcceptF,gspCacheFirstF,gspCacheBuildF,gspCacheAskF]

theorem gspCacheLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gspProgram env e r k) : Tree.gcRunLe gspCacheProgram env e r k := by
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
    exact .call ia (by unfold gspCacheProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gspPopulateBudget (Ax : Tree) : List Tree → Nat
  | [] => 1000
  | p::ps => gsuChkCost Ax .leaf p+gspPopulateBudget Ax ps+1000

theorem gspCachePopulate_run (Ax : Tree) : ∀ ts : List Tree,
    Tree.gcRunLe gspCacheProgram [.fork Ax (Tree.encEnv ts)] gspCachePopulateF
      (gspCacheEncode (gspCache Ax ts)) (gspPopulateBudget Ax ts)
  | [] => by simp only [gspPopulateBudget,gspCache,gspCacheEncode,List.map_nil,Tree.encEnv]; gc_run
  | p::ps => by
    have ic := gspCacheLift (gspLift (r15SearchLift (gsuChk_cost Ax .leaf p)))
    have ir := gspCachePopulate_run Ax ps
    simp only [gspPopulateBudget,gspCache,gspCacheEncode,List.map_cons,Tree.encEnv]
    gc_run

def gspCachedAcceptBudget (kN s : Tree) : Tree → Nat
  | .stem (.fork _ grade) => 40*Tree.gcSz s+gsuLLCost grade kN+1000
  | _ => 1000

theorem gspCacheAccept_run (kN s r : Tree) :
    Tree.gcRunLe gspCacheProgram [.fork kN (.fork s r)] gspCacheAcceptF
      (gtBool (gspCachedAccept kN s r)) (gspCachedAcceptBudget kN s r) := by
  cases r with
  | leaf => simp only [gspCachedAccept,gspCachedAcceptBudget]; gc_run
  | fork a b => simp only [gspCachedAccept,gspCachedAcceptBudget]; gc_run
  | stem r =>
    cases r with
    | leaf => simp only [gspCachedAccept,gspCachedAcceptBudget]; gc_run
    | stem a => simp only [gspCachedAccept,gspCachedAcceptBudget]; gc_run
    | fork q grade =>
      have ie := gspCacheLift (gspLift (r15SearchLift (gsuEq_cost q s)))
      have il := gspCacheLift (gspLift (r15SearchLift (gsuLL_cost grade kN).1))
      by_cases he : q=s
      · rw [decide_eq_true he] at ie
        simp only [gspCachedAccept,gspCachedAcceptBudget,decide_eq_true he,Bool.true_and]
        gc_run
      · rw [decide_eq_false he] at ie
        simp only [gspCachedAccept,gspCachedAcceptBudget,decide_eq_false he,Bool.false_and]
        gc_run

def gspCacheFirstBudget (kN s : Tree) : List (Tree × Tree) → Nat
  | [] => 1000
  | (_,r)::cs => gspCachedAcceptBudget kN s r+gspCacheFirstBudget kN s cs+1000

theorem gspCacheFirst_run (kN s : Tree) : ∀ cs : List (Tree × Tree),
    Tree.gcRunLe gspCacheProgram [.fork kN (.fork s (gspCacheEncode cs))] gspCacheFirstF
      (gtOpt id (gspCacheFirst kN s cs)) (gspCacheFirstBudget kN s cs)
  | [] => by simp only [gspCacheEncode,gspCacheFirst,gspCacheFirstBudget,List.map_nil,Tree.encEnv]; gc_run
  | (p,r)::cs => by
    have ia := gspCacheAccept_run kN s r
    have ir := gspCacheFirst_run kN s cs
    cases hb : gspCachedAccept kN s r with
    | false =>
      rw [hb] at ia
      simp only [gspCacheEncode,gspCacheFirst,gspCacheFirstBudget,List.map_cons,Tree.encEnv,
        hb,Bool.false_eq_true,↓reduceIte]
      gc_run
    | true =>
      rw [hb] at ia
      simp only [gspCacheEncode,gspCacheFirst,gspCacheFirstBudget,List.map_cons,Tree.encEnv,
        hb,↓reduceIte]
      gc_run

def gspCacheState (Ax : Tree) (n : Nat) (cs : List (Tree × Tree)) : Tree :=
  .fork Ax (.fork (Tree.num n) (gspCacheEncode cs))

def gspCacheBuildBudget (Ax : Tree) (n : Nat) : Nat :=
  r15SearchGenerateBudget 0 n+r15SearchCollectCost (r15SearchRows n)+
    gspPopulateBudget Ax (r15SearchCandidates (r15SearchRows n))+2000

theorem gspCacheBuild_run (Ax : Tree) (n : Nat) :
    Tree.gcRunLe gspCacheProgram [.fork Ax (Tree.num n)] gspCacheBuildF
      (gspCacheState Ax n (gspCache Ax (r15SearchCandidates (r15SearchRows n))))
      (gspCacheBuildBudget Ax n) := by
  have ib := gspCacheLift (gspLift (r15SearchIter_run n 0 (r15SearchRows 0)))
  rw [r15SearchExtend_correct,r15SearchIterCost_rows,Nat.zero_add] at ib
  simp only [r15SearchRows,r15SearchStateTree,r15SearchEncode,Tree.num,
    List.map_cons,List.map_nil,Tree.encEnv] at ib
  have ic := gspCacheLift (gspLift (r15SearchCollect_run (r15SearchRows n)))
  have ip := gspCachePopulate_run Ax (r15SearchCandidates (r15SearchRows n))
  simp only [gspCacheState,gspCacheBuildBudget]
  gc_run

def gspCacheAskInput (kN s state : Tree) : Tree := .fork kN (.fork s state)

theorem gspCacheAsk_run (Ax kN s : Tree) (n : Nat) (cs : List (Tree × Tree)) :
    Tree.gcRunLe gspCacheProgram [gspCacheAskInput kN s (gspCacheState Ax n cs)] gspCacheAskF
      (.fork (gspCacheState Ax n cs) (gtOpt id (gspCacheFirst kN s cs)))
      (gspCacheFirstBudget kN s cs+1000) := by
  have iq := gspCacheFirst_run kN s cs
  simp only [gspCacheAskInput,gspCacheState]
  gc_run

theorem gspCacheProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspCacheProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspCacheProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspCacheBuildT : Tree := Tree.fxEntry gspCacheProgram 36
def gspCacheAskT : Tree := Tree.fxEntry gspCacheProgram 37

theorem gspCacheBuild_tree (Ax : Tree) (n : Nat) : ∃ m,
    Tree.EvalC gspCacheBuildT (.fork Ax (Tree.num n))
      (gspCacheState Ax n (gspCache Ax (r15SearchCandidates (r15SearchRows n)))) m ∧
      m ≤ 437*gspCacheBuildBudget Ax n+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspCacheBuild_run Ax n).toRunC
  have hw := (Tree.gcRunC_le (P := gspCacheProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspCacheProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspCacheProgram) (f := 36) (body := gspCacheBuildF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspCacheAsk_tree (Ax kN s : Tree) (n : Nat) (cs : List (Tree × Tree)) : ∃ m,
    Tree.EvalC gspCacheAskT (gspCacheAskInput kN s (gspCacheState Ax n cs))
      (.fork (gspCacheState Ax n cs) (gtOpt id (gspCacheFirst kN s cs))) m ∧
      m ≤ 437*(gspCacheFirstBudget kN s cs+1000)+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspCacheAsk_run Ax kN s n cs).toRunC
  have hw := (Tree.gcRunC_le (P := gspCacheProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspCacheProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspCacheProgram) (f := 37) (body := gspCacheAskF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

/-- An individual previously checked result can change under a changed Ax.
Consequently this implementation has no request for replacing the stored Ax. -/
theorem gspCache_theory_counterexample :
    let p := gpwPAx (Tree.num 2) .leaf
    gpwAccept .leaf p.size r15SearchKTarget p=false ∧
    gpwAccept (.fork .leaf r15SearchKTarget) p.size r15SearchKTarget p=true := by
  decide +kernel

end Gat
end TreeCalculus
