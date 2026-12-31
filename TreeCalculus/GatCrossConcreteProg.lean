/-
# Compiled indexed checker and bounded search program

**`gh14ChkT_run`** realizes the structural checker mirror on every raw
certificate. **`gh14Search_run`** executes bounded enumeration and the
literal indexed acceptance test. The inherited first-order table is a
proved literal prefix, including all quoted own-modal helpers.

Not proved here. The final search-code fixed point and simultaneous
soundness are separate clients. No practical enumeration bound is claimed.
-/
import TreeCalculus.GatCrossConcreteMirror

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gh14BuildF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.fork (.stem (.fork .leaf (.var 1))) (.fork (.stem (.fork .leaf (.stem (.var 0)))) (Tree.quoteFO gtiI))))

def gh14DispatchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) (.case (.var 1) (.stem (.fork (Tree.quoteFO (gh14Atom 0)) (.stem .leaf))) (.case (.var 0) (.stem (.fork (Tree.quoteFO (gh14Atom 1)) (.stem .leaf))) .leaf .leaf) .leaf) (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 3) (.call 27 (.fork (.call 38 (.fork (.var 8) (.var 3))) (.fork (.var 5) (.fork (.var 1) (.call 40 (.fork (.var 8) (.fork (.var 3) (.var 0)))))))) (.case (.var 0) (.call 27 (.fork (.call 38 (.fork (.var 9) (.var 4))) (.fork (.var 6) (.fork (.var 2) (.call 40 (.fork (.var 9) (.fork (.var 4) (.var 1)))))))) .leaf .leaf) .leaf))) (.case (.call 0 (.fork (.var 1) (.fork .leaf .leaf))) (.case (.call 0 (.fork (.var 1) (Tree.quoteFO (Tree.fork Tree.leaf (Tree.num 1))))) (.case (.call 0 (.fork (.var 1) (Tree.quoteFO gh14CrossTag))) (.case (.call 0 (.fork (.var 1) (Tree.quoteFO gh14InclTag))) .leaf (.call 42 (.fork (.var 6) (.fork (.var 4) (.fork (.var 3) (.var 1))))) .leaf) (.call 41 (.fork (.var 6) (.fork (.var 3) (.var 1)))) .leaf) (.case (.var 1) .leaf .leaf (.call 27 (.fork (.call 38 (.fork (.var 8) (.var 6))) (.fork (.var 5) (.fork (.var 1) (.call 40 (.fork (.var 8) (.fork (.var 6) (.var 0))))))))) .leaf) (.case (.var 1) .leaf .leaf (.call 22 (.fork (Tree.quoteFO gpbAx) (.fork (.call 40 (.fork (.var 8) (.fork (.var 6) (.var 1)))) (.call 40 (.fork (.var 8) (.fork (.var 6) (.var 0)))))))) .leaf))))

def gh14ChkF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 26 (.fork (.call 38 (.fork (.var 3) (.var 1))) (.fork (Tree.quoteFO gbe14Data) (.var 0)))) (.call 39 (.fork (.var 3) (.fork (.var 1) (.var 0)))) (.stem (.var 0)) .leaf)))

def gh14ReflF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 5) (.call 28 (.fork (.call 38 (.fork (.var 9) (.var 5))) (.fork (.var 7) (.fork (.var 3) (.fork (.var 1) (.var 0)))))) (.case (.var 0) (.call 28 (.fork (.call 38 (.fork (.var 10) (.var 6))) (.fork (.var 8) (.fork (.var 4) (.fork (.var 2) (.var 1)))))) .leaf .leaf) .leaf))))))

def gh14InclF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 5) (.case (.call 5 (.fork (.call 2 (.fork (.call 2 (.fork (.call 2 (.fork (.var 3) (.var 3))) (.call 2 (.fork (.call 3 (.var 3)) (.call 3 (.var 3)))))) (.call 2 (.fork (.call 3 (.var 0)) (Tree.quoteFO (gpwN 30)))))) (.var 1))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.call 38 (.fork (.var 12) (.var 6))) (.fork (.fork (.var 4) (.var 1)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.call 38 (.fork (.var 12) (.var 10))) (.fork (.fork (.var 2) (.var 1)) (.stem .leaf)))))) (.call 3 (.var 8)))) .leaf) (.case (.var 0) (.case (.call 5 (.fork (.call 2 (.fork (.call 2 (.fork (.call 2 (.fork (.var 4) (.var 4))) (.call 2 (.fork (.call 3 (.var 4)) (.call 3 (.var 4)))))) (.call 2 (.fork (.call 3 (.var 1)) (Tree.quoteFO (gpwN 30)))))) (.var 2))) .leaf (.stem (.fork (.fork .leaf (.fork (.fork (.stem .leaf) (.fork (.call 38 (.fork (.var 13) (.var 7))) (.fork (.fork (.var 5) (.var 2)) (.stem .leaf)))) (.fork (.stem .leaf) (.fork (.call 38 (.fork (.var 13) (.var 11))) (.fork (.fork (.var 3) (.var 2)) (.stem .leaf)))))) (.call 3 (.var 9)))) .leaf) .leaf .leaf) .leaf)))))))

def gh14AccF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 40 (.fork (.var 7) (.fork (.var 5) (.var 1)))) .leaf (.case (.var 0) .leaf .leaf (.case (.call 0 (.fork (.var 1) (.var 3))) .leaf (.call 5 (.fork (.var 1) (.var 7))) .leaf)) .leaf)))))

def gh14AnyF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.call 43 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 3)))))) (.call 44 (.fork (.var 9) (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.stem .leaf) .leaf))))))

def gh14SearchF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 44 (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.fork (.var 0) (.call 18 (.var 1))))))))))

def gh14RootF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 1) (.call 45 (.fork (.var 3) (.fork (.var 1) (.var 0)))) (.case (.var 0) (.call 45 (.fork (.var 4) (.fork (.var 2) (.var 1)))) .leaf .leaf) .leaf)))

def gh14Prog : List Tree.FO := gbe14OwnProg ++
  [gh14BuildF,gh14DispatchF,gh14ChkF,gh14ReflF,gh14InclF,gh14AccF,gh14AnyF,gh14SearchF,gh14RootF]

theorem gh14Prog_agree {f : Nat} {b : Tree.FO} (h : gbe14OwnProg[f]?=some b) :
    gh14Prog[f]?=some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold gh14Prog
  rw [List.getElem?_append_left hf]
  exact h

theorem gh14OwnLift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gbe14OwnProg env e r) : Tree.Run gh14Prog env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (gh14Prog_agree hf) ib

theorem gh14OldLift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gpwProg env e r) : Tree.Run gh14Prog env e r :=
  gh14OwnLift (gbe14OwnLift (gbe14OldRun h))

theorem gh14Prog_wf : Tree.WFP gh14Prog := by
  intro f b h
  have hall : gh14Prog.all (fun b => gtWfeB gh14Prog.length b 1)=true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall b (List.mem_of_getElem? h))

theorem gh14Build_run (S : Tree) (i : Bool) :
    Tree.Run gh14Prog [.fork S (gh14Index i)] gh14BuildF (gh14SearchOf S i) := by
  unfold gh14BuildF gh14SearchOf gh14PairT gfbComp
  repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem gh14Refl_run (S t pl : Tree) :
    Tree.Run gh14Prog [.fork S (.fork t pl)] gh14ReflF (gh14ReflT S t pl) := by
  rcases pl with _ | _ | ⟨jN,_ | _ | ⟨kN,_ | _ | ⟨φ,w⟩⟩⟩
  all_goals try (solve | unfold gh14ReflT gh14ReflF;repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
  cases hj : gh14Decode jN with
  | none =>
    rcases jN with _ | ⟨_ | _ | ⟨_,_⟩⟩ | ⟨_,_⟩
    all_goals first
      | contradiction
      | (simp only [gh14ReflT,hj]
         unfold gh14ReflF
         repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
  | some j =>
    have he := gh14Decode_code hj
    subst jN
    have ib := gh14Build_run S j
    have ir := gh14OwnLift (gbe14OwnRefl_run (gh14SearchOf S j) t (.fork kN (.fork φ w)))
    cases j <;> simp only [gh14ReflT,gh14Decode_index] <;> unfold gh14ReflF gh14Index gtBool <;>
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

/-- The inclusion guard is computed by old binary arithmetic, not a host test. -/
theorem gh14Incl_run (S : Tree) (i : Bool) (t pl : Tree) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) (.fork t pl))] gh14InclF (gh14InclT S i t pl) := by
  rcases pl with _ | _ | ⟨jN,_ | _ | ⟨a,_ | _ | ⟨b,φ⟩⟩⟩
  all_goals try (solve | unfold gh14InclT gh14InclF;repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
  cases hj : gh14Decode jN with
  | none =>
    rcases jN with _ | ⟨_ | _ | ⟨_,_⟩⟩ | ⟨_,_⟩
    all_goals first
      | contradiction
      | (simp only [gh14InclT,hj]
         unfold gh14InclF
         repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
  | some j =>
    have he := gh14Decode_code hj
    subst jN
    have ibi := gh14Build_run S i
    have ibj := gh14Build_run S j
    have iaa := gh14OldLift (gpwAdd_run a a)
    have isa := gh14OldLift (gpwSizeB_run a)
    have iss := gh14OldLift (gpwAdd_run (gpwSizeB a) (gpwSizeB a))
    have iad := gh14OldLift (gpwAdd_run (gpwAdd a a) (gpwAdd (gpwSizeB a) (gpwSizeB a)))
    have isp := gh14OldLift (gpwSizeB_run φ)
    have iap := gh14OldLift (gpwAdd_run (gpwSizeB φ) (gpwN 30))
    have iag := gh14OldLift (gpwAdd_run
      (gpwAdd (gpwAdd a a) (gpwAdd (gpwSizeB a) (gpwSizeB a))) (gpwAdd (gpwSizeB φ) (gpwN 30)))
    have il := gh14OldLift (gpwLL_run (gh14InclGrade a φ) b).1
    have iz := gh14OldLift (gpwSizeB_run t)
    cases hb : (gpwLL (gh14InclGrade a φ) b).1
    · rw [hb] at il
      cases j <;> simp only [gh14InclT,gh14Decode_index,hb,Bool.false_eq_true,ite_false] <;>
        unfold gh14InclF gh14InclGrade gh14Index gtBool at * <;>
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      all_goals gpw_call il
      all_goals repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [hb] at il
      cases j <;> simp only [gh14InclT,gh14Decode_index,hb,ite_true] <;>
        unfold gh14InclF gh14InclGrade gh14Index gtBool gh14Q gbe14OwnQ gpwEv gpwImp gpwOptT at * <;>
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      all_goals gpw_call il
      all_goals repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

mutual
theorem gh14ChkT_run (S : Tree) (i : Bool) (t : Tree) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) t)] gh14ChkF (gh14ChkT S i t) := by
  have ib := gh14Build_run S i
  have io := gh14OwnLift (gbe14OwnChkT_run (gh14SearchOf S i) t)
  rcases gbe14OwnChkT_shape (gh14SearchOf S i) t with he | ⟨φ,cT,he⟩
  · rw [he] at io
    have id := gh14Dispatch_run S i t
    simp only [gh14ChkT.eq_def,he]
    unfold gh14ChkF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call io
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  · rw [he] at io
    simp only [gh14ChkT.eq_def,he]
    unfold gh14ChkF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call io
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
termination_by (t.size,1)
decreasing_by exact Prod.Lex.right _ (by omega)

theorem gh14Dispatch_run (S : Tree) (i : Bool) (t : Tree) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) t)] gh14DispatchF (gh14DispatchT S i t) := by
  cases t with
  | leaf =>
    cases i <;> rw [gh14DispatchT.eq_def] <;>
      unfold gh14DispatchF gh14Index gtBool gh14Private gpwOptT
    all_goals repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | stem pl =>
    rcases pl with _ | _ | ⟨jN,_ | _ | ⟨kN,p⟩⟩
    all_goals try (solve | rw [gh14DispatchT.eq_def];unfold gh14DispatchF;repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
    cases hj : gh14Decode jN with
    | none =>
      rcases jN with _ | ⟨_ | _ | ⟨_,_⟩⟩ | ⟨_,_⟩
      all_goals first
        | contradiction
        | (simp only [gh14DispatchT.eq_def,hj]
           unfold gh14DispatchF
           repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)
    | some j =>
      have he := gh14Decode_code hj
      subst jN
      have ib := gh14Build_run S j
      have ip := gh14ChkT_run S j p
      have inc := gh14OwnLift (gbe14OwnNec_run (gh14SearchOf S j)
        (.stem (.fork (gh14Index j) (.fork kN p))) kN (gh14ChkT S j p))
      cases j <;> simp only [gh14DispatchT.eq_def,gh14Decode_index] <;>
        unfold gh14DispatchF gh14Index gtBool at * <;>
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | fork tag pl =>
    have ie1 := gh14OldLift (gpwEq_run tag (.fork .leaf .leaf))
    have ie2 := gh14OldLift (gpwEq_run tag (.fork .leaf (Tree.num 1)))
    have ie3 := gh14OldLift (gpwEq_run tag gh14CrossTag)
    have ie4 := gh14OldLift (gpwEq_run tag gh14InclTag)
    by_cases hm : tag=.fork .leaf .leaf
    · subst tag
      rw [decide_eq_true (rfl : Tree.fork Tree.leaf Tree.leaf=.fork .leaf .leaf)] at ie1
      simp only [gh14DispatchT.eq_def,ite_true]
      cases pl with
      | leaf =>
        unfold gh14DispatchF
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        gpw_call ie1
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      | stem p =>
        unfold gh14DispatchF
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        gpw_call ie1
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      | fork p q =>
        have ip := gh14ChkT_run S i p
        have iq := gh14ChkT_run S i q
        have im := gh14OwnLift (gbe14OwnLift (gbe14MP_run gpbAx (gh14ChkT S i p) (gh14ChkT S i q)))
        unfold gh14DispatchF
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        gpw_call ie1
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [decide_eq_false hm] at ie1
      by_cases hn : tag=.fork .leaf (Tree.num 1)
      · subst tag
        rw [decide_eq_true (rfl : Tree.fork Tree.leaf (Tree.num 1)=.fork .leaf (Tree.num 1))] at ie2
        simp only [gh14DispatchT.eq_def,hm,ite_false,ite_true]
        cases pl with
        | leaf =>
          unfold gh14DispatchF
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie1
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie2
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        | stem p =>
          unfold gh14DispatchF
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie1
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie2
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        | fork kN p =>
          have ib := gh14Build_run S i
          have ip := gh14ChkT_run S i p
          have inc := gh14OwnLift (gbe14OwnNec_run (gh14SearchOf S i)
            (.fork (.fork .leaf (Tree.num 1)) (.fork kN p)) kN (gh14ChkT S i p))
          unfold gh14DispatchF
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie1
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie2
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      · rw [decide_eq_false hn] at ie2
        by_cases hr : tag=gh14CrossTag
        · subst tag
          rw [decide_eq_true (rfl : gh14CrossTag=gh14CrossTag)] at ie3
          have ir := gh14Refl_run S (.fork gh14CrossTag pl) pl
          simp only [gh14DispatchT.eq_def,hm,hn,ite_false,ite_true]
          unfold gh14DispatchF
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie1
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie2
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          gpw_call ie3
          repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
        · rw [decide_eq_false hr] at ie3
          by_cases hi : tag=gh14InclTag
          · subst tag
            rw [decide_eq_true (rfl : gh14InclTag=gh14InclTag)] at ie4
            have ih := gh14Incl_run S i (.fork gh14InclTag pl) pl
            simp only [gh14DispatchT.eq_def,hm,hn,hr,ite_false,ite_true]
            unfold gh14DispatchF
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie1
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie2
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie3
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie4
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
          · rw [decide_eq_false hi] at ie4
            simp only [gh14DispatchT.eq_def,hm,hn,hr,hi,ite_false]
            unfold gh14DispatchF
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie1
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie2
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie3
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
            gpw_call ie4
            repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
termination_by (t.size,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by simp_all only [Tree.size];omega)
end
def gh14AccB (S : Tree) (i : Bool) (kN t φ : Tree) : Bool :=
  match gh14ChkT S i t with
  | .stem (.fork ψ cT) => decide (ψ=φ) && (gpwLL cT kN).1
  | _ => false

theorem gh14Acc_iff {S kN t φ : Tree} {i : Bool} :
    gh14AccB S i kN t φ=true ↔ ∃ c, gh14R S i t φ c ∧ c≤gpwVal kN := by
  have hr := gh14ChkT_rel S i t
  cases hc : gh14Chk S i t with
  | none =>
    have he : gh14ChkT S i t=.leaf := by simpa only [hc,gpwRelO] using hr
    constructor
    · simp [gh14AccB,he]
    · rintro ⟨c,hc',hk⟩
      have hh := gh14Chk_of_R hc'
      rw [hc] at hh
      cases hh
  | some v =>
    obtain ⟨ψ,c⟩ := v
    rw [hc] at hr
    obtain ⟨cT,he,hv⟩ := hr
    simp only [gh14AccB,he,Bool.and_eq_true,decide_eq_true_eq,gpwLL_eq,hv]
    constructor
    · rintro ⟨rfl,hk⟩
      exact ⟨c,gh14R_of_chk _ _ _ _ _ hc,hk⟩
    · rintro ⟨d,hd,hk⟩
      have hh := gh14Chk_of_R hd
      rw [hc] at hh
      have hp := Option.some.inj hh
      cases hp
      exact ⟨rfl,hk⟩

theorem gh14Acc_run (S : Tree) (i : Bool) (kN t φ : Tree) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) (.fork kN (.fork t φ)))]
      gh14AccF (gtBool (gh14AccB S i kN t φ)) := by
  have ic := gh14ChkT_run S i t
  rcases gh14ChkT_shape S i t with hc | ⟨ψ,cT,hc⟩
  · rw [hc] at ic
    simp only [gh14AccB,hc]
    unfold gh14AccF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    gpw_call ic
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  · rw [hc] at ic
    have ie := gh14OldLift (gpwEq_run ψ φ)
    have il := gh14OldLift (gpwLL_run cT kN).1
    by_cases he : ψ=φ
    · rw [decide_eq_true he] at ie
      simp only [gh14AccB,hc,decide_eq_true he,Bool.true_and]
      unfold gh14AccF
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ic
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ie
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [decide_eq_false he] at ie
      simp only [gh14AccB,hc,decide_eq_false he,Bool.false_and]
      unfold gh14AccF
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ic
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ie
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem gh14Any_run (S : Tree) (i : Bool) (kN φ : Tree) : ∀ ts : List Tree,
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) (.fork kN (.fork φ (Tree.encEnv ts))))]
      gh14AnyF (gtBool (ts.any (fun t => gh14AccB S i kN t φ)))
  | [] => by unfold gh14AnyF Tree.encEnv List.any;repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | t::ts => by
    have ia := gh14Acc_run S i kN t φ
    have ih := gh14Any_run S i kN φ ts
    cases hb : gh14AccB S i kN t φ
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.false_or]
      unfold gh14AnyF Tree.encEnv
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ia
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    · rw [hb] at ia
      simp only [List.any_cons,hb,Bool.true_or]
      unfold gh14AnyF Tree.encEnv
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
      gpw_call ia
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

def gh14SearchB (S : Tree) (i : Bool) (kN φ : Tree) : Bool :=
  (gpwAll (gpwVal kN)).any (fun t => gh14AccB S i kN t φ)

theorem gh14SearchB_iff {S kN φ : Tree} {i : Bool} :
    gh14SearchB S i kN φ=true ↔ gh14Prv S i (gpwVal kN) φ := by
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩ := List.any_eq_true.1 h
    obtain ⟨c,hc,hk⟩ := gh14Acc_iff.1 ha
    exact ⟨t,c,hc,hk⟩
  · rintro ⟨t,c,hc,hk⟩
    exact List.any_eq_true.2 ⟨t,gpwAll_complete _ _ (by rw [← gh14R_size hc];exact hk),
      gh14Acc_iff.2 ⟨c,hc,hk⟩⟩

theorem gh14Search_run (S : Tree) (i : Bool) (kN φ : Tree) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) (.fork kN φ))] gh14SearchF
      (gtBool (gh14SearchB S i kN φ)) := by
  have ia := gh14OldLift (gpwAll_run (gpwVal kN) kN rfl)
  have ih := gh14Any_run S i kN φ (gpwAll (gpwVal kN))
  unfold gh14SearchF gh14SearchB
  repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

theorem gh14Root_run (S : Tree) (i : Bool) (q : Tree) (r : Tree)
    (h : Tree.Run gh14Prog [.fork S (.fork (gh14Index i) q)] gh14SearchF r) :
    Tree.Run gh14Prog [.fork S (.fork (gh14Index i) q)] gh14RootF r := by
  cases i <;> unfold gh14RootF gh14Index gtBool at * <;>
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

end Gat
end TreeCalculus
