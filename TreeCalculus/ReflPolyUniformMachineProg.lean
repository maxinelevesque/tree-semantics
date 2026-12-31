/-
# The all-rule evaluator as an accepted fixed program

**`rpu14Full_checked`** checks a fixed first-order evaluator whose S branch
calls the affine copier under a normal clock. **`rpu14FullStep_run`** and
**`rpu14Full_eval`** connect its compiled entry to the strict machine and
its exact, decoded tree result, with the operational copy and time bounds
stated explicitly.

Not proved here. Deriving those two bounds from a computably checked resource
descriptor, generating its clocks, and the compatible hierarchy remain
separate obligations. These lemmas do not turn a host bound into a validator.
-/
import TreeCalculus.ReflPolyUniformMachine

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def rpu14FullRetFO : FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) (.stem (.var 1)) .leaf (.case (.var 1) .leaf .leaf (.case (.var 1) (.fork (.fork (.var 5) (.var 0)) (.var 2)) (.case (.var 0) (.case (.var 1) .leaf .leaf (.fork (.fork (.var 1) (.var 0)) (.fork (.fork (.stem (.stem .leaf)) (.var 8)) (.var 5)))) (.case (.var 0) (.fork (.fork (.var 2) (.var 7)) (.var 4)) .leaf .leaf) .leaf) .leaf))))

def rpu14FullStepFO : FO :=
  (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 4) .leaf (.stem (.var 0)) (.case (.var 1) .leaf .leaf (.case (.var 1) (.call 5 (.fork .leaf (.fork (.stem (.var 0)) (.var 2)))) (.call 5 (.fork .leaf (.fork (.fork (.var 0) (.var 1)) (.var 3)))) (.case (.var 1) (.call 5 (.fork .leaf (.fork (.var 0) (.var 4)))) (.case (.call 4 (.fork (.fork (.var 8) .leaf) (.var 3))) .leaf .leaf (.fork (.fork (.var 2) (.var 1)) (.fork (.fork (.stem .leaf) (.fork (.var 3) (.var 0))) (.var 7)))) (.case (.var 4) (.call 5 (.fork .leaf (.fork (.var 1) (.var 6)))) (.fork (.fork (.var 1) (.var 0)) (.var 7)) (.fork (.fork (.var 4) (.var 1)) (.fork (.fork .leaf (.var 0)) (.var 8))))))))))

def rpu14FullInitFO : FO :=
  (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.fork (.var 1) (.var 0)) .leaf))))

def rpu14FullOutFO : FO :=
  (.case (.call 8 (.fork (.var 1) .leaf)) .leaf (.var 0) .leaf)

def rpu14FullMore : List RptDef :=
  [.plain rpu14FullRetFO,.plain rpu14FullStepFO,.plain rpu14FullInitFO,
    .fold 7 6 6 .keep .keep .keep,.plain rpu14FullOutFO]
def rpu14FullDefs : List RptDef := rpu14CopyDefs++rpu14FullMore
def rpu14FullProg : List FO := rptProg rpu14FullDefs
def rpu14FullSigs : List RptSig := (rptCheck rpu14FullDefs).getD []

theorem rpu14Full_checked : rptCheck rpu14FullDefs=some rpu14FullSigs := by decide +kernel

def rpu14FullTree : Tree := fxEntry rpu14FullProg 9

theorem rpu14FullRet_run (n r k : Tree) :
    Run rpu14FullProg [fork n (fork r k)]
      ((RptDef.plain rpu14FullRetFO).body 5) (rpu14FullRet r k) := by
  cases k with
  | leaf => repeat rpt_step
  | stem k => repeat rpt_step
  | fork frame rest =>
    cases frame with
    | leaf => repeat rpt_step
    | stem frame => repeat rpt_step
    | fork tag pl =>
      cases tag with
      | leaf => repeat rpt_step
      | fork a b => repeat rpt_step
      | stem tag =>
        cases tag with
        | leaf => cases pl <;> repeat rpt_step
        | fork a b => repeat rpt_step
        | stem tag => cases tag <;> repeat rpt_step

theorem rpu14CopyValue_run (m : Nat) (p t : Tree) :
    Run rpu14CopyProg [fork (fork (num m) p) t]
      ((RptDef.plain rpu14CopyOutFO).body 4) (rpu14CopyValue m t) := by
  have hf := rpu14CopyFold_run m p t
  unfold rpu14CopyValue
  cases he : rpu14CopyIter m (rpu14CopyActive t leaf) with
  | leaf =>
    rw [he] at hf
    exact .caseFork (.var rfl) (.caseLeaf (.call (.fork (.var rfl) (.var rfl)) rfl hf) .leaf)
  | stem r =>
    rw [he] at hf
    exact .caseFork (.var rfl) (.caseStem (.call (.fork (.var rfl) (.var rfl)) rfl hf) (.var rfl))
  | fork a b =>
    rw [he] at hf
    exact .caseFork (.var rfl) (.caseFork (.call (.fork (.var rfl) (.var rfl)) rfl hf) .leaf)

theorem rpu14CopyValue_call (B : Nat) (t : Tree) {env : List Tree} {e : FO}
    (he : Run rpu14FullProg env e (fork (fork (num B) leaf) t)) :
    Run rpu14FullProg env (.call 4 e) (rpu14CopyValue B t) := by
  have hh := rpc14MachineRun_prefix rpu14FullMore (rpu14CopyValue_run B leaf t)
  exact .call he rfl hh

syntax "rpu14_step" : tactic
macro_rules
  | `(tactic| rpu14_step) => `(tactic| first
    | rpt_step
    | refine Tree.Run.caseLeaf (by assumption) ?_
    | refine Tree.Run.caseStem (by assumption) ?_
    | refine Tree.Run.caseFork (by assumption) ?_)

theorem rpu14FullStep_run (B : Nat) (tail pair c : Tree) :
    Run rpu14FullProg [fork (fork tail (fork (num B) pair)) c]
      ((RptDef.plain rpu14FullStepFO).body 6) (rpu14FullStep B c) := by
  rcases c with _ | r | ⟨_ | _ | ⟨_ | u | ⟨_ | x | ⟨w,x⟩,y⟩,a⟩,k⟩
  all_goals first
    | ((repeat rpu14_step); done)
    | (have hr := rpu14FullRet_run leaf (stem a) k; (repeat rpu14_step); done)
    | (have hr := rpu14FullRet_run leaf (fork u a) k; (repeat rpu14_step); done)
    | (have hr := rpu14FullRet_run leaf y k; (repeat rpu14_step); done)
    | (cases a <;>
        first
        | ((repeat rpu14_step); done)
        | (have hr := rpu14FullRet_run leaf w k; (repeat rpu14_step); done))
    | (have hc : Run rpu14FullProg
           [x,y,stem x,a,fork (stem x) y,k,
             fork (fork (stem x) y) a,pair,num B,fork (num B) pair,tail,
             fork (fork (fork (stem x) y) a) k,
             fork tail (fork (num B) pair),fork (fork tail (fork (num B) pair)) (fork (fork (fork (stem x) y) a) k)]
           (.call 4 (.fork (.fork (.var 8) .leaf) (.var 3))) (rpu14CopyValue B a) :=
         rpu14CopyValue_call B a (.fork (.fork (.var rfl) .leaf) (.var rfl))
       cases he : rpu14CopyValue B a with
       | leaf => rw [he] at hc; simp only [rpu14FullStep,he]; repeat rpu14_step
       | stem r => rw [he] at hc; simp only [rpu14FullStep,he]; repeat rpu14_step
       | fork a1 a2 => rw [he] at hc; simp only [rpu14FullStep,he]; repeat rpu14_step)

theorem rpu14FullInit_run (tail B t x s : Tree) :
    Run rpu14FullProg [fork (fork tail (fork B (fork t x))) s]
      ((RptDef.plain rpu14FullInitFO).body 7) (rpu14FullActive t x leaf) := by
  repeat rpt_step

theorem rpu14FullFold_run : ∀ (m B : Nat) (t x s : Tree),
    Run rpu14FullProg [fork (fork (num m) (fork (num B) (fork t x))) s]
      (rptFoldBody 8 7 6 6 .keep .keep .keep)
      (rpu14FullIter B m (rpu14FullActive t x leaf))
  | 0,B,t,x,s => by
    have h0 := rpu14FullInit_run leaf (num B) t x s
    repeat rpt_step
  | m+1,B,t,x,s => by
    have ih := rpu14FullFold_run m B t x s
    have hs := rpu14FullStep_run B (stem (num m)) (fork t x)
      (rpu14FullIter B m (rpu14FullActive t x leaf))
    repeat rpt_step

theorem rpu14FullOut_run {B a b r n m} (h : Rpu14Bounded B a b r n) (hm : n≤m) (s : Tree) :
    Run rpu14FullProg [fork (fork (num m) (fork (num B) (fork a b))) s]
      ((RptDef.plain rpu14FullOutFO).body 9) r := by
  have hf := rpu14FullFold_run m B a b leaf
  rw [rpu14Full_clock h hm] at hf
  exact .caseFork (.var rfl) (.caseStem (.call (.fork (.var rfl) .leaf) rfl hf) (.var rfl))

theorem rpu14Full_eval {B a b r n m} (h : Rpu14Bounded B a b r n) (hm : n≤m) (s : Tree) :
    Eval rpu14FullTree (fork (fork (num m) (fork (num B) (fork a b))) s) r := by
  apply (rpt_eval_iff rpu14Full_checked
    (show rpu14FullDefs[9]?=some (.plain rpu14FullOutFO) from rfl) _ _).1
  exact rpu14FullOut_run h hm s

end Tree
end TreeCalculus
