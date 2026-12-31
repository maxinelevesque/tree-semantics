/-
# A compiled controller checking only the newly admitted exact-size row

The closed entry builds the initial size-zero store internally, then threads
the actual returned table through extension. Query 30 uses retained row lookup,
not cumulative collection. Loop 31 calls only that row query. The empty context,
Ax and target are unchanged throughout a run; proof grade is separate from the
number of additional scheduled rounds.

Not proved here: validation of arbitrary external checkpoints, suspension inside
a checker, physical sharing or allocation, universal speedup, theory migration,
or a strategic-agent equivalence theorem. Remote validation pending.
-/
import TreeCalculus.GatSearchPushStability

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Input is `(Ax,(grade,(target,(bound,rows))))`; only row `bound` is checked. -/
def gspQueryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf .leaf
          (.call 28 (.fork (.var 7) (.fork (.var 5)
            (.fork (.var 3) (.call 21 (.fork (.var 1) (.var 0))))))))))

def gspLoopF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 9) (.fork (.var 2) (.call 30 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 2)))))) (.case (.call 30 (.fork (.var 8) (.fork (.var 6) (.fork (.var 4) (.var 3))))) (.call 31 (.fork (.var 0) (.fork (.var 8) (.fork (.call 1 (.var 6)) (.fork (.var 4) (.call 24 (.var 3))))))) (.fork (.var 4) (.stem (.var 0))) .leaf) .leaf))))))

/-- No store or exhaustion assertion is accepted by this closed entry. -/
def gspEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 31 (.fork (.var 3) (.fork (.var 1) (.fork .leaf
        (.fork (.var 0) (.fork .leaf (.fork .leaf .leaf))))))))

def gspProgram : List Tree.FO := r15SearchProgram ++ [gspQueryF,gspLoopF,gspEntryF]

theorem gspLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe r15SearchProgram env e r k) :
    Tree.gcRunLe gspProgram env e r k := by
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
    exact .call ia (by unfold gspProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gspQueryInput (Ax kN s : Tree) (n : Nat) : Tree :=
  .fork Ax (.fork kN (.fork s (r15SearchStateTree n (r15SearchRows n))))

def gspQueryBudget (Ax kN : Tree) (n : Nat) : Nat :=
  r15SearchLookupCost n +
    gsuAnyCost (gsc14AcceptBound Ax.size kN.size n) (gsc14SizedCount n)+1000

theorem gspQuery_run (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe gspProgram [gspQueryInput Ax kN s n] gspQueryF
      (gtOpt id (gspWitness Ax s n)) (gspQueryBudget Ax kN n) := by
  have il := gspLift (r15SearchLookup_run (r15SearchRows n) n)
  rw [r15SearchRows_lookup n n (Nat.le_refl _)] at il
  have ia := gspLift (r15SearchFirst_run Ax kN s
    (gsc14AcceptBound Ax.size kN.size n) (gsc14Sized n) (by
      intro t ht
      exact gsc14Accept_bound Ax kN t s _ _ (Nat.le_refl _)
        (by have := (gsc14Sized_mem n t).1 ht; omega)))
  simp only [gsc14Acc_eq,hk,gsc14Sized_length] at ia
  simp only [gspQueryInput,gspQueryBudget,gspWitness,r15SearchStateTree]
  gc_run

def gspLoopInput (Ax kN s : Tree) (d n : Nat) : Tree :=
  .fork (Tree.num d) (.fork Ax (.fork kN (.fork s (r15SearchStateTree n (r15SearchRows n)))))

def gspInput (Ax s : Tree) (d : Nat) : Tree := .fork (Tree.num d) (.fork Ax s)

/-- A sum over reached rounds. Generation, lookup, checking, increment, routing,
and output packaging are all paid. The successful branch does not pay later rounds. -/
def gspLoopBudget (Ax kN s : Tree) (n : Nat) : Nat → Nat
  | 0 => gspQueryBudget Ax kN n+2000
  | d+1 => match gspWitness Ax s n with
    | some _ => gspQueryBudget Ax kN n+2000
    | none => gspQueryBudget Ax kN n+r15SearchStepBudget n+
      100*(Tree.gcSz kN+1)+gspLoopBudget Ax (gpwInc kN) s (n+1) d+2000

def gspBudget (Ax s : Tree) (d : Nat) : Nat := gspLoopBudget Ax .leaf s 0 d+1000

theorem gspLoop_run (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe gspProgram [gspLoopInput Ax kN s d n] gspLoopF
      (r15SearchControllerOutput (gspSpec Ax s n d)) (gspLoopBudget Ax kN s n d) := by
  induction d generalizing n kN with
  | zero =>
    have iq := gspQuery_run Ax kN s n hk
    simp only [gspLoopInput,r15SearchControllerOutput,gspSpec,gspLoopBudget,r15SearchStateTree,Tree.num]
    gc_run
  | succ d ih =>
    have iq := gspQuery_run Ax kN s n hk
    have is := gspLift (r15SearchStep_run n (r15SearchRows n))
    rw [r15SearchStep_correct,r15SearchStepCost_rows] at is
    have ii := gspLift (r15SearchLift (gsuInc_cost kN))
    have ir := ih (gpwInc kN) (n+1) (by rw [gpwInc_val,hk])
    cases hw : gspWitness Ax s n with
    | none =>
      rw [hw] at iq
      simp only [gspLoopInput,r15SearchControllerOutput,gspSpec,hw,
        gspLoopBudget,r15SearchStateTree,Tree.num]
      gc_run
    | some t =>
      rw [hw] at iq
      simp only [gspLoopInput,r15SearchControllerOutput,gspSpec,hw,
        gspLoopBudget,r15SearchStateTree,Tree.num]
      gc_run

theorem gspEntry_run (Ax s : Tree) (d : Nat) :
    Tree.gcRunLe gspProgram [gspInput Ax s d] gspEntryF
      (r15SearchControllerOutput (gspSpec Ax s 0 d)) (gspBudget Ax s d) := by
  have il := gspLoop_run Ax .leaf s d 0 rfl
  simp only [gspLoopInput,r15SearchRows,r15SearchStateTree,r15SearchEncode,
    List.map_cons,List.map_nil,Tree.encEnv,Tree.num] at il
  simp only [gspInput,gspBudget]
  gc_run

theorem gspProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspControllerT : Tree := Tree.fxEntry gspProgram 32
def gspResumeT : Tree := Tree.fxEntry gspProgram 31

theorem gspController_tree (Ax s : Tree) (d : Nat) : ∃ m,
    Tree.EvalC gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (gspSpec Ax s 0 d)) m ∧
      m ≤ 437*gspBudget Ax s d+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspEntry_run Ax s d).toRunC
  have hw := (Tree.gcRunC_le (P := gspProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspProgram_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := gspProgram) (f := 32) (body := gspEntryF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspController_exact (Ax s r : Tree) (d : Nat) :
    Tree.Eval gspControllerT (gspInput Ax s d) r ↔
      r=r15SearchControllerOutput (r15SearchControllerSpec Ax s 0 d) := by
  obtain ⟨m,hm,_⟩ := gspController_tree Ax s d
  rw [gspSpec_full Ax s d 0 (gspBefore_zero Ax s)] at hm
  constructor
  · intro h; exact Tree.Eval.det h hm.eval
  · intro h; rw [h]; exact hm.eval

theorem gspController_cost {Ax s r : Tree} {d m : Nat}
    (h : Tree.EvalC gspControllerT (gspInput Ax s d) r m) :
    m ≤ 437*gspBudget Ax s d+18 := by
  obtain ⟨j,hj,hb⟩ := gspController_tree Ax s d
  obtain ⟨_,hm⟩ := Tree.EvalC.det h hj
  omega

/-- Native soundness of the actual returned certificate and its exact grade. -/
theorem gspController_sound {Ax s t : Tree} {d n : Nat}
    (h : Tree.Eval gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (n,some t))) :
    t.size=n ∧ GpwChkR Ax .leaf t s n := by
  have he := (gspController_exact Ax s _ d).1 h
  have hs := (r15SearchControllerOutput_injective _ _ he).symm
  rw [← gspSpec_full Ax s d 0 (gspBefore_zero Ax s)] at hs
  exact gspSpec_sound Ax s d 0 n t hs

theorem gspController_exhaustion (Ax s : Tree) (d : Nat) :
    Tree.Eval gspControllerT (gspInput Ax s d)
      (r15SearchControllerOutput (d,none)) ↔ ¬gpwPrv Ax d s := by
  rw [gspController_exact]
  constructor
  · intro h
    have he := r15SearchControllerOutput_injective _ _ h
    simpa only [Nat.zero_add] using (r15SearchController_exhaustion Ax s d 0).1
      (by simpa only [Prod.snd,Nat.zero_add] using (congrArg Prod.snd he).symm)
  · intro h
    have hn := (r15SearchController_exhaustion Ax s d 0).2 (by simpa only [Nat.zero_add] using h)
    rw [r15SearchController_none_terminal Ax s d 0 hn,Nat.zero_add]

/-- The successful or exhausted returned state has canonical rows and a truthful
earlier-prefix invariant, obtained from this execution rather than a caller flag. -/
theorem gspController_returned {Ax s : Tree} {d : Nat} {p : Nat × Option Tree}
    (h : Tree.Eval gspControllerT (gspInput Ax s d) (r15SearchControllerOutput p)) :
    p=gspSpec Ax s 0 d ∧ gspBefore Ax s p.1 := by
  have he := (gspController_exact Ax s _ d).1 h
  have hp := r15SearchControllerOutput_injective _ _ he
  rw [← gspSpec_full Ax s d 0 (gspBefore_zero Ax s)] at hp
  exact ⟨hp,by rw [hp]; exact gspSpec_before Ax s d 0 (gspBefore_zero Ax s)⟩

end Gat
end TreeCalculus
