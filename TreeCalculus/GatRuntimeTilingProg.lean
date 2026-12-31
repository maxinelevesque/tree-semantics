/-
# Compiled previous-slot checker and direct size-bounded search

**`r14TilingChk_run`** computes the structural checker on every certificate,
including malformed framing. **`r14TilingCheckT_spec`** characterizes exact
accepted goal/endpoint and serialized budget. **`r14TilingCore_eval`** runs
the new exhaustive search using the compiled exact-size generator directly.

Not proved here. The literal self-code fixed point, accepted-stream
soundness and closed runtime chains are proved in subsequent modules.
-/
import TreeCalculus.GatRuntimeTilingBase

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def r14TilingAgF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.stem (.fork (.stem (.fork (.stem (.fork .leaf (.fork (.fork (.fork .leaf (.fork .leaf (.var 1))) (.fork .leaf (Tree.quoteFO gtiI))) .leaf))) (.fork (.stem (.fork .leaf (.var 5))) (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf (.stem (.var 3)))) (Tree.quoteFO gtiI)))) (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf (.stem (.var 1)))) (Tree.quoteFO gtiI)))) (.fork (.stem (.fork .leaf (.stem (.var 0)))) (Tree.quoteFO gtiI))))))) (Tree.quoteFO Tree.fstT))) (Tree.quoteFO Tree.sndT)))))

def r14TilingNextF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.call 1 (.var 5)) (.fork (.var 3) (.fork (.call 27 (.fork (.var 10) (.fork (.var 3) (.fork (.var 8) (.var 5))))) (.fork (.var 1) (.var 0))))))))) .leaf)))

def r14TilingSeedF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 11 (.fork (Tree.quoteFO gpbAx) (.fork (.call 3 (.var 0)) (.fork (.var 0) (.fork (.stem .leaf) (.fork (.fork (.stem (.fork .leaf (.var 5))) (.var 3)) (.fork (.var 1) (.stem .leaf)))))))) .leaf (.stem (.fork (.call 3 (.var 7)) (.fork (.var 6) (.fork (.var 4) (.var 2))))) .leaf))))

def r14TilingChkF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf (.call 28 (.fork (.var 4) (.fork (.var 2) (.call 30 (.fork (.var 4) (.fork (.var 2) (.var 0))))))) (.call 29 (.var 2)))))

def r14TilingAccF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 30 (.fork (.var 7) (.fork (.var 5) (.var 0)))) .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.fork (.var 3) (.fork (.var 1) (.var 0))) (.var 8))) .leaf (.call 5 (.fork (.var 6) (.var 11))) .leaf)))) .leaf)))))

def r14TilingAnyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 31 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 1)))))) (.call 32 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.stem .leaf) .leaf))))))

def r14TilingSearchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 32 (.fork (.var 7) (.fork (.var 3) (.fork (.var 1) (.fork (.fork (.var 5) (.var 0)) (.call 23 (.call 25 (.var 1))))))))))))

def r14TilingProg : List Tree.FO := gsc14BinaryProgram ++
  [r14TilingAgF,r14TilingNextF,r14TilingSeedF,r14TilingChkF,
    r14TilingAccF,r14TilingAnyF,r14TilingSearchF]

theorem r14TilingProg_agree {f : Nat} {b : Tree.FO}
    (h : gsc14BinaryProgram[f]? = some b) : r14TilingProg[f]? = some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold r14TilingProg
  rw [List.getElem?_append_left hf]
  exact h

theorem r14TilingOld_agree {f : Nat} {b : Tree.FO}
    (h : gpwProg[f]? = some b) : r14TilingProg[f]? = some b := by
  apply r14TilingProg_agree
  have hf := (List.getElem?_eq_some_iff.mp h).1
  have hs : gsc14SizedProgram[f]? = some b := by
    unfold gsc14SizedProgram
    rw [List.getElem?_append_left hf]
    exact h
  have hf' := (List.getElem?_eq_some_iff.mp hs).1
  unfold gsc14BinaryProgram
  rw [List.getElem?_append_left hf']
  exact hs

theorem r14TilingOld {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gpwProg env e r) : Tree.Run r14TilingProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r14TilingOld_agree hf) ib

theorem r14TilingSizedLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gsc14BinaryProgram env e r k) : Tree.Run r14TilingProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (r14TilingProg_agree hf) ib
  | weaken _ _ ih => exact ih

theorem r14TilingProg_wf : Tree.WFP r14TilingProg := by
  intro f b h
  have hall : r14TilingProg.all (fun b => gtWfeB r14TilingProg.length b 1) = true := by
    decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall b (List.mem_of_getElem? h))

theorem r14TilingAg_run (S G d kN : Tree) :
    Tree.Run r14TilingProg [.fork S (.fork G (.fork d kN))]
      r14TilingAgF (r14TilingAgOf S G d kN) := by
  unfold r14TilingAgF r14TilingAgOf r14TilingQ r14TilingPairT gfbComp gtiSel
  repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  all_goals exact Tree.quoteFO_run _ _ _

theorem r14TilingNext_run (S d r : Tree) :
    Tree.Run r14TilingProg [.fork S (.fork d r)] r14TilingNextF (r14TilingNext S d r) := by
  cases r with
  | leaf => unfold r14TilingNext r14TilingNextF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | fork a b => unfold r14TilingNext r14TilingNextF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | stem u =>
    rcases u with _ | _ | ⟨jN,_ | _ | ⟨G,_ | _ | ⟨B,x⟩⟩⟩
    all_goals try (solve | unfold r14TilingNext r14TilingNextF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
    have ii := r14TilingOld (gpwInc_run jN)
    have ia := r14TilingAg_run S G d jN
    unfold r14TilingNext r14TilingNextF r14TilingState
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem r14TilingSeed_run (t : Tree) :
    Tree.Run r14TilingProg [t] r14TilingSeedF (r14TilingSeedOut t) := by
  rcases t with _ | _ | ⟨G,_ | _ | ⟨B,_ | _ | ⟨x,p⟩⟩⟩
  all_goals try (solve | unfold r14TilingSeedOut r14TilingSeedF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
  have ia := r14TilingOld (gpwAcc_run gpbAx (gpwSizeB p) p (gtiSafe G B x))
  have ip := r14TilingOld (gpwSizeB_run p)
  have iz := r14TilingOld (gpwSizeB_run (.fork G (.fork B (.fork x p))))
  cases hb : r14TilingSeedB G B x p
  · simp only [r14TilingSeedOut,hb,Bool.false_eq_true,ite_false]
    change Tree.Run r14TilingProg _ gpwAccF (gtBool (r14TilingSeedB G B x p)) at ia
    rw [hb] at ia
    unfold r14TilingSeedF gtiSafe gpwEv gfbComp at *
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call ia
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    all_goals exact Tree.quoteFO_run _ _ _
  · simp only [r14TilingSeedOut,hb,ite_true]
    change Tree.Run r14TilingProg _ gpwAccF (gtBool (r14TilingSeedB G B x p)) at ia
    rw [hb] at ia
    unfold r14TilingSeedF r14TilingState gtiSafe gpwEv gfbComp at *
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call ia
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    all_goals exact Tree.quoteFO_run _ _ _

/-- Exact structural checker execution, including all malformed inputs. -/
theorem r14TilingChk_run (S d : Tree) : ∀ t,
    Tree.Run r14TilingProg [.fork S (.fork d t)] r14TilingChkF (r14TilingChk S d t)
  | .leaf => by unfold r14TilingChk r14TilingChkF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | .stem t => by
    have ic := r14TilingChk_run S d t
    have inext := r14TilingNext_run S d (r14TilingChk S d t)
    unfold r14TilingChk r14TilingChkF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | .fork G pl => by
    have iseed := r14TilingSeed_run (.fork G pl)
    unfold r14TilingChk r14TilingChkF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem r14TilingAcc_run (S d kN target t : Tree) :
    Tree.Run r14TilingProg [.fork S (.fork d (.fork kN (.fork target t)))]
      r14TilingAccF (gtBool (r14TilingAccB S d kN target t)) := by
  have ic := r14TilingChk_run S d t
  rcases r14TilingChk_shape S d t with he | ⟨jN,G,B,x,he⟩
  · rw [he] at ic
    simp only [r14TilingAccB,he]
    unfold r14TilingAccF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call ic
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  · rw [he] at ic
    have ie := r14TilingOld (gpwEq_run (.fork G (.fork B x)) target)
    have il := r14TilingOld (gpwLL_run jN kN).1
    by_cases heq : .fork G (.fork B x) = target
    · rw [decide_eq_true heq] at ie
      simp only [r14TilingAccB,he,r14TilingState,decide_eq_true heq,Bool.true_and]
      unfold r14TilingAccF r14TilingState at *
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ic
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ie
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [decide_eq_false heq] at ie
      simp only [r14TilingAccB,he,r14TilingState,decide_eq_false heq,Bool.false_and]
      unfold r14TilingAccF r14TilingState at *
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ic
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ie
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem r14TilingAny_run (S d kN target : Tree) : ∀ ts : List Tree,
    Tree.Run r14TilingProg [.fork S (.fork d (.fork kN (.fork target (Tree.encEnv ts))))]
      r14TilingAnyF (gtBool (ts.any (r14TilingAccB S d kN target)))
  | [] => by unfold Tree.encEnv List.any r14TilingAnyF; repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | t::ts => by
    have ia := r14TilingAcc_run S d kN target t
    have ih := r14TilingAny_run S d kN target ts
    cases hb : r14TilingAccB S d kN target t
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.false_or]
      unfold r14TilingAnyF Tree.encEnv
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ia
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.true_or]
      unfold r14TilingAnyF Tree.encEnv
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ia
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem r14TilingSearch_run (S G d kN z : Tree) :
    Tree.Run r14TilingProg [.fork S (r14TilingQuery G d kN z)] r14TilingSearchF
      (gtBool (r14TilingSearchB S G d kN z)) := by
  have iu := r14TilingSizedLift (gsc14Unary_run (gpwVal kN) kN kN.size rfl (Nat.le_refl _))
  have ig := r14TilingSizedLift (gsc14BinaryLift (gsc14SizedAll_run (gpwVal kN)))
  have ia := r14TilingAny_run S d kN (.fork G z) (gsc14SizedAll (gpwVal kN))
  unfold r14TilingQuery r14TilingSearchB r14TilingSearchF
  repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

/-- The separate new compiled acceptance checker. -/
def r14TilingCheckT : Tree := Tree.fxEntry r14TilingProg 31

theorem r14TilingCheck_eval (S d kN target t : Tree) :
    Tree.Eval r14TilingCheckT (.fork S (.fork d (.fork kN (.fork target t))))
      (gtBool (r14TilingAccB S d kN target t)) :=
  ((Tree.fxCompile_exact r14TilingProg r14TilingProg_wf
    (f := 31) (body := r14TilingAccF) rfl).2 _ _).1 (r14TilingAcc_run S d kN target t)

/-- Acceptance binds both the goal and the exact runtime child call. -/
theorem r14TilingCheckT_spec (S G d kN B x t : Tree) :
    Tree.Eval r14TilingCheckT (.fork S (.fork d (.fork kN (.fork (.fork G (.fork B x)) t)))) Tree.tt ↔
      ∃ jN, r14TilingChk S d t = r14TilingState jN G B x ∧ t.size ≤ gpwVal kN := by
  rw [← r14TilingAcc_iff S G d kN B x t]
  constructor
  · intro h
    have he := Tree.Eval.det h (r14TilingCheck_eval S d kN (.fork G (.fork B x)) t)
    cases hb : r14TilingAccB S d kN (.fork G (.fork B x)) t
    · rw [hb] at he; cases he
    · rfl
  · intro h
    have he := r14TilingCheck_eval S d kN (.fork G (.fork B x)) t
    simpa only [h,gtBool,Tree.tt] using he

/-- Compiled search body, with a literal search-code parameter still explicit. -/
def r14TilingCoreT : Tree := Tree.fxEntry r14TilingProg 33

theorem r14TilingCore_eval (S G d kN z : Tree) :
    Tree.Eval r14TilingCoreT (.fork S (r14TilingQuery G d kN z))
      (gtBool (r14TilingSearchB S G d kN z)) :=
  ((Tree.fxCompile_exact r14TilingProg r14TilingProg_wf
    (f := 33) (body := r14TilingSearchF) rfl).2 _ _).1 (r14TilingSearch_run S G d kN z)

end Gat
end TreeCalculus
