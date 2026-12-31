/-
# Observation-selected paid installation and actual use

Two opponents agree at budgets 0, 1 and 2, then return different payloads at
the same exact cost 3. One runtime loop selects distinct executable updates,
preserves a public anchor, and then actually runs the installed code on its
protected target. The initial program realizes neither target. Installation
allowance (one primitive) and EvalC execution costs are separate measures.

Zero fuel, timeout exhaustion, timeout followed by success, early exit, and
payload erasure retaining reported timing are explicit controls. Erasure
invariance is proved first on the code-free receiver interface. The two
affordable installations cannot realize each other's protected target.

Not proved here. This is a native one-receiver formation example, not N5's
reciprocal three-agent theorem, a GAT migration certificate, or an imported
external communication instance. Internal runtime/wall-clock timing is not an accessible policy
channel; allocation/peak/expanded-output bounds remain separate obligations.
-/
import TreeCalculus.GatAdaptiveLoop15Runtime

namespace TreeCalculus
namespace Gat

def r15LoopAnchor : Tree := .fork .leaf .leaf

/-- A real program: leaf query retains the anchor; stem query uses a newly
installed constant arrow. It is not a task label or an assumed success flag. -/
def r15LoopProgram (answer : Tree) : Tree :=
  .fork (.fork r15LoopAnchor (.fork .leaf answer)) .leaf

def r15LoopInitial : Tree := r15LoopProgram r15LoopAnchor

def r15LoopCapability (bit : Bool) : Tree := r15LoopProgram (gtBool bit)

def r15LoopTarget : Tree := .stem .leaf

theorem r15LoopProgram_anchor (answer : Tree) :
    Tree.EvalC (r15LoopProgram answer) .leaf r15LoopAnchor 1 :=
  Tree.EvalC.tleaf _ _ _

theorem r15LoopProgram_target (answer : Tree) :
    Tree.EvalC (r15LoopProgram answer) r15LoopTarget answer 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k _ _)

theorem r15LoopInitial_missing (bit : Bool) :
    ¬ Tree.Eval r15LoopInitial r15LoopTarget (gtBool bit) := by
  intro h
  have he := Tree.Eval.det h (r15LoopProgram_target r15LoopAnchor).eval
  cases bit <;> cases he

theorem r15LoopCapability_incompatible (bit : Bool) :
    ¬ Tree.Eval (r15LoopCapability bit) r15LoopTarget (gtBool (!bit)) := by
  intro h
  have he := Tree.Eval.det h (r15LoopProgram_target (gtBool bit)).eval
  cases bit <;> cases he

/-- Actual primitive installation grammar. There is one affordable addition,
chosen between incompatible arrows. Runtime execution is charged separately. -/
inductive r15LoopPaidUpdate : Tree → Nat → Tree → Prop where
  | install (bit : Bool) : r15LoopPaidUpdate r15LoopInitial 1 (r15LoopCapability bit)

theorem r15LoopPaidUpdate_zero (code : Tree) :
    ¬ r15LoopPaidUpdate r15LoopInitial 0 code := by intro h; cases h

theorem r15LoopPaidUpdate_choices {cost : Nat} {code : Tree}
    (h : r15LoopPaidUpdate r15LoopInitial cost code) :
    cost = 1 ∧ ∃ bit, code = r15LoopCapability bit := by
  cases h with
  | install bit => exact ⟨rfl,bit,rfl⟩

/-- State is fork currentBudget currentExecutable. -/
def r15LoopExample (erased : Bool) : r15LoopSpec where
  budget := .split (.var 0) (.lit .leaf) (.lit .leaf) (.var 1)
  view := if erased then r15LoopEraseData else .var 0
  next := .split (.var 0)
    (.split (.var 1) (.lit .leaf) (.lit .leaf) (.fork (.stem (.var 1)) (.var 0)))
    (.var 2)
    (.split (.var 1)
      (.fork (.var 0) (.lit (r15LoopCapability false)))
      (.fork (.var 1) (.lit (r15LoopCapability true)))
      (.fork (.var 2) (.lit (r15LoopCapability false))))
  halt := .var 0
  output := .split (.var 0) (.lit r15LoopInitial) (.lit r15LoopInitial) (.var 0)

def r15LoopStart : Tree := .fork (Tree.num 0) r15LoopInitial

def r15LoopOpponent (bit : Bool) : Tree :=
  .fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf (gtBool bit)))

theorem r15LoopOpponent_run (bit : Bool) (W : Tree) :
    Tree.EvalC (r15LoopOpponent bit) (gfbSelf W) (gtBool bit) 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k _ _) (Tree.EvalC.k _ _)

def r15LoopObservation (bit : Bool) (b : Nat) : Option (Tree × Nat) :=
  if 3 ≤ b then some (gtBool bit,3) else none

theorem r15LoopOpponent_observe (bit : Bool) (W : Tree) (b : Nat) :
    gac14Observe b (r15LoopOpponent bit) (gfbSelf W) = r15LoopObservation bit b := by
  by_cases hb : 3 ≤ b
  · simpa [r15LoopObservation, hb] using
      (gac14Observe_hit.2 ⟨r15LoopOpponent_run bit W,hb⟩)
  · have hn : ∀ r j, Tree.EvalC (r15LoopOpponent bit) (gfbSelf W) r j → b < j := by
      intro r j h
      have he := (Tree.EvalC.det h (r15LoopOpponent_run bit W)).2
      omega
    simpa [r15LoopObservation, hb] using gac14Observe_none.2 hn

def r15LoopExampleReceive (erased bit : Bool) (b : Nat) : Tree :=
  r15LoopView (r15LoopExample erased) (r15LoopObservation bit b)

/-- A receiver history equality with its entire reported timing intact. This
statement mentions no raw opponent program and grants no inspection channel. -/
theorem r15LoopErasedReceive_equal (b : Nat) :
    r15LoopExampleReceive true false b = r15LoopExampleReceive true true b := by
  by_cases hb : 3 ≤ b <;>
    simp [r15LoopExampleReceive, r15LoopObservation, hb, r15LoopView, r15LoopExample]

theorem r15LoopErased_history (fuel : Nat) (s : Tree) (history : List r15LoopEvent) :
    r15LoopRun (r15LoopExample true) (r15LoopExampleReceive true false) fuel s history =
    r15LoopRun (r15LoopExample true) (r15LoopExampleReceive true true) fuel s history :=
  r15LoopRun_accessible _ r15LoopErasedReceive_equal fuel s history

def r15LoopExpectedHistory (bit : Bool) : List r15LoopEvent :=
  [⟨3,gac14ObsCode (some (gtBool bit,3))⟩,⟨2,.leaf⟩,⟨1,.leaf⟩,⟨0,.leaf⟩]

def r15LoopRepaired (bit : Bool) : r15LoopAnswer :=
  ⟨.fork (Tree.num 3) (r15LoopCapability bit), r15LoopCapability bit,
    r15LoopExpectedHistory bit⟩

theorem r15LoopExample_zero (bit : Bool) :
    r15LoopRun (r15LoopExample false) (r15LoopExampleReceive false bit)
      0 r15LoopStart [] = ⟨r15LoopStart,r15LoopInitial,[]⟩ := rfl

/-- Both worlds have three genuine timeouts, with no installation yet. -/
theorem r15LoopExample_timeout (bit : Bool) :
    r15LoopRun (r15LoopExample false) (r15LoopExampleReceive false bit)
      3 r15LoopStart [] =
      ⟨.fork (Tree.num 3) r15LoopInitial,r15LoopInitial,
        [⟨2,.leaf⟩,⟨1,.leaf⟩,⟨0,.leaf⟩]⟩ := by
  cases bit <;> rfl

/-- Any excess runtime allowance exits at the first success; the generated
program is the same for all k. The distinguishing observation is number 4. -/
theorem r15LoopExample_success (bit : Bool) (k : Nat) :
    r15LoopRun (r15LoopExample false) (r15LoopExampleReceive false bit)
      (k+4) r15LoopStart [] = r15LoopRepaired bit := by
  cases bit <;> rfl

theorem r15LoopExample_erased (bit : Bool) (k : Nat) :
    r15LoopRun (r15LoopExample true) (r15LoopExampleReceive true bit)
      (k+4) r15LoopStart [] =
      ⟨.fork (Tree.num 3) (r15LoopCapability false),r15LoopCapability false,
        [⟨3,.fork .leaf (Tree.num 3)⟩,⟨2,.leaf⟩,⟨1,.leaf⟩,⟨0,.leaf⟩]⟩ := by
  cases bit <;> rfl

theorem r15LoopExample_source (bit : Bool) (k : Nat) :
    r15LoopSource (r15LoopExample false) (r15LoopOpponent bit)
      (r15LoopCompile (r15LoopExample false)) (k+4) r15LoopStart = r15LoopRepaired bit := by
  have hr : r15LoopReceive (r15LoopExample false) (r15LoopOpponent bit)
      (r15LoopCompile (r15LoopExample false)) = r15LoopExampleReceive false bit := by
    funext b
    simp only [r15LoopReceive, r15LoopCompile, r15LoopOpponent_observe,
      r15LoopExampleReceive]
  unfold r15LoopSource
  rw [hr]
  exact r15LoopExample_success bit k

theorem r15LoopExample_compiled (bit : Bool) (k : Nat) :
    Tree.EvalC (r15LoopCompile (r15LoopExample false))
      (r15LoopInput (r15LoopOpponent bit) (k+4) r15LoopStart)
      (r15LoopAnswerCode (r15LoopRepaired bit))
      (r15LoopW (r15LoopExample false) (r15LoopOpponent bit)
        (r15LoopCompile (r15LoopExample false)) (k+4) r15LoopStart + 1942) := by
  simpa only [r15LoopExample_source] using
    r15LoopForward (r15LoopExample false) (r15LoopOpponent bit) (k+4) r15LoopStart

theorem r15LoopExample_zero_compiled (bit : Bool) :
    Tree.EvalC (r15LoopCompile (r15LoopExample false))
      (r15LoopInput (r15LoopOpponent bit) 0 r15LoopStart)
      (r15LoopAnswerCode ⟨r15LoopStart,r15LoopInitial,[]⟩)
      (r15LoopW (r15LoopExample false) (r15LoopOpponent bit)
        (r15LoopCompile (r15LoopExample false)) 0 r15LoopStart + 1942) :=
  r15LoopForward _ _ _ _

theorem r15LoopExample_timeout_compiled (bit : Bool) :
    Tree.EvalC (r15LoopCompile (r15LoopExample false))
      (r15LoopInput (r15LoopOpponent bit) 3 r15LoopStart)
      (r15LoopAnswerCode ⟨.fork (Tree.num 3) r15LoopInitial,r15LoopInitial,
        [⟨2,.leaf⟩,⟨1,.leaf⟩,⟨0,.leaf⟩]⟩)
      (r15LoopW (r15LoopExample false) (r15LoopOpponent bit)
        (r15LoopCompile (r15LoopExample false)) 3 r15LoopStart + 1942) := by
  have hr : r15LoopReceive (r15LoopExample false) (r15LoopOpponent bit)
      (r15LoopCompile (r15LoopExample false)) = r15LoopExampleReceive false bit := by
    funext b
    simp only [r15LoopReceive, r15LoopCompile, r15LoopOpponent_observe,
      r15LoopExampleReceive]
  simpa only [r15LoopSource, hr, r15LoopExample_timeout] using
    r15LoopForward (r15LoopExample false) (r15LoopOpponent bit) 3 r15LoopStart

def r15LoopErasedAnswer : r15LoopAnswer :=
  ⟨.fork (Tree.num 3) (r15LoopCapability false),r15LoopCapability false,
    [⟨3,.fork .leaf (Tree.num 3)⟩,⟨2,.leaf⟩,⟨1,.leaf⟩,⟨0,.leaf⟩]⟩

theorem r15LoopErased_source (bit : Bool) (k : Nat) :
    r15LoopSource (r15LoopExample true) (r15LoopOpponent bit)
      (r15LoopCompile (r15LoopExample true)) (k+4) r15LoopStart = r15LoopErasedAnswer := by
  have hr : r15LoopReceive (r15LoopExample true) (r15LoopOpponent bit)
      (r15LoopCompile (r15LoopExample true)) = r15LoopExampleReceive true bit := by
    funext b
    simp only [r15LoopReceive, r15LoopCompile, r15LoopOpponent_observe,
      r15LoopExampleReceive]
  unfold r15LoopSource
  rw [hr]
  exact r15LoopExample_erased bit k

theorem r15LoopErased_compiled (bit : Bool) (k : Nat) :
    Tree.EvalC (r15LoopCompile (r15LoopExample true))
      (r15LoopInput (r15LoopOpponent bit) (k+4) r15LoopStart)
      (r15LoopAnswerCode r15LoopErasedAnswer)
      (r15LoopW (r15LoopExample true) (r15LoopOpponent bit)
        (r15LoopCompile (r15LoopExample true)) (k+4) r15LoopStart + 1942) := by
  simpa only [r15LoopErased_source] using
    r15LoopForward (r15LoopExample true) (r15LoopOpponent bit) (k+4) r15LoopStart

theorem r15LoopExample_different_updates :
    (r15LoopRepaired false).value ≠ (r15LoopRepaired true).value := by
  intro he
  change r15LoopCapability false = r15LoopCapability true at he
  have h0 : Tree.Eval (r15LoopCapability false) r15LoopTarget (gtBool false) :=
    (r15LoopProgram_target (gtBool false)).eval
  have h1 : Tree.Eval (r15LoopCapability true) r15LoopTarget (gtBool true) :=
    (r15LoopProgram_target (gtBool true)).eval
  rw [he] at h0
  have hf := Tree.Eval.det h0 h1
  cases hf

/-- Execute the returned program on the protected target with budget 2.
Decoding inspects the actual interpreter result; it never reads a task label. -/
def r15LoopUseFO : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 1 (.fork (gac14Lit (Tree.num 2))
        (.fork (.var 1) (.stem .leaf)))) .leaf .leaf (.var 1)))

def r15LoopUse : Tree := Tree.fxEntry (gac14ObsProg ++ [r15LoopUseFO]) 6

theorem r15LoopUse_run (bit : Bool) (state : Tree) (history : List r15LoopEvent) :
    r15LoopSimW 2 (r15LoopCapability bit) r15LoopTarget ≤ 8000 ∧
      Tree.EvalC r15LoopUse
        (r15LoopAnswerCode ⟨state,r15LoopCapability bit,history⟩)
        (gtBool bit) (r15LoopSimW 2 (r15LoopCapability bit) r15LoopTarget+1616) := by
  obtain ⟨ks,NS,hs,hl,hu⟩ := gac14Sim_hit
    (r15LoopProgram_target (gtBool bit)) (show 2 ≤ 2 from Nat.le_refl 2)
  have hk := r15LoopNodes_le hs
  have hm := r15LoopMeter_of_run hs 12001 (by omega)
  have heq : r15LoopSimW 2 (r15LoopCapability bit) r15LoopTarget = NS := by
    change r15LoopSimW 2 (r15LoopProgram (gtBool bit)) r15LoopTarget = NS
    unfold r15LoopSimW
    rw [hm]
    rfl
  have hs' := gac14Run_append hs [r15LoopUseFO]
  obtain ⟨kl,hlit⟩ := gac14Lit_run (gac14ObsProg ++ [r15LoopUseFO])
    [r15LoopHistory history,r15LoopCapability bit,
      .fork (r15LoopCapability bit) (r15LoopHistory history),state,
      r15LoopAnswerCode ⟨state,r15LoopCapability bit,history⟩] (Tree.num 2)
  have hex : ∃ k, Tree.gcRunC (gac14ObsProg ++ [r15LoopUseFO])
      [r15LoopAnswerCode ⟨state,r15LoopCapability bit,history⟩] r15LoopUseFO (gtBool bit) k
      (NS+1598) := garMk
    (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.caseFork
          (Tree.gcRunC.call
            (Tree.gcRunC.fork hlit
              (Tree.gcRunC.fork (Tree.gcRunC.var (i := 1) rfl)
                (Tree.gcRunC.stem Tree.gcRunC.leaf)))
            (show (gac14ObsProg ++ [r15LoopUseFO])[1]? = some garSimF from rfl) hs')
          (Tree.gcRunC.var (i := 1) rfl))))
    (by simp only [gac14LitW, Tree.num] <;> omega)
  obtain ⟨k,h⟩ := hex
  have he := gcEntry_sim (f := 6) (body := r15LoopUseFO) rfl h
  rw [heq]
  exact ⟨hu,he.cast (by omega)⟩

theorem r15LoopCompose {f g a middle result : Tree} {m n : Nat}
    (hg : Tree.EvalC g a middle m) (hf : Tree.EvalC f middle result n) :
    Tree.EvalC (gfbComp f g) a result (m+n+2) :=
  (Tree.EvalC.s (Tree.EvalC.k _ _) hg hf).cast (by omega)

def r15LoopRepairedClient : Tree := gfbComp r15LoopUse (r15LoopCompile (r15LoopExample false))

/-- Actual paid repair: the controller produces the selected executable,
and this single composed program executes it to the requested target.
The anchor law is derived for that installed program; it was not a premise. -/
theorem r15LoopPaidRepair (bit : Bool) (k : Nat) :
    r15LoopPaidUpdate r15LoopInitial 1 (r15LoopRepaired bit).value ∧
    Tree.EvalC (r15LoopRepaired bit).value .leaf r15LoopAnchor 1 ∧
    r15LoopSimW 2 (r15LoopCapability bit) r15LoopTarget ≤ 8000 ∧
      Tree.EvalC r15LoopRepairedClient
        (r15LoopInput (r15LoopOpponent bit) (k+4) r15LoopStart) (gtBool bit)
        (r15LoopW (r15LoopExample false) (r15LoopOpponent bit)
          (r15LoopCompile (r15LoopExample false)) (k+4) r15LoopStart +
            r15LoopSimW 2 (r15LoopCapability bit) r15LoopTarget + 3560) := by
  obtain ⟨hw,he⟩ := r15LoopUse_run bit (.fork (Tree.num 3) (r15LoopCapability bit))
    (r15LoopExpectedHistory bit)
  exact ⟨.install bit, r15LoopProgram_anchor _, hw,
    (r15LoopCompose (r15LoopExample_compiled bit k) he).cast (by omega)⟩

def r15LoopErasedClient : Tree := gfbComp r15LoopUse (r15LoopCompile (r15LoopExample true))

theorem r15LoopErasedClient_run (bit : Bool) (k : Nat) :
    Tree.EvalC r15LoopErasedClient
      (r15LoopInput (r15LoopOpponent bit) (k+4) r15LoopStart) (gtBool false)
      (r15LoopW (r15LoopExample true) (r15LoopOpponent bit)
        (r15LoopCompile (r15LoopExample true)) (k+4) r15LoopStart +
          r15LoopSimW 2 (r15LoopCapability false) r15LoopTarget + 3560) := by
  obtain ⟨_,he⟩ := r15LoopUse_run false (.fork (Tree.num 3) (r15LoopCapability false))
    r15LoopErasedAnswer.history
  exact (r15LoopCompose (r15LoopErased_compiled bit k) he).cast (by omega)

theorem r15LoopErasedClient_fails_true (k : Nat) :
    ¬ Tree.Eval r15LoopErasedClient
      (r15LoopInput (r15LoopOpponent true) (k+4) r15LoopStart) (gtBool true) := by
  intro h
  have he := Tree.Eval.det h (r15LoopErasedClient_run true k).eval
  cases he

/-- Uniform choice cannot solve two incompatible tasks on identical receiver
histories. Histories include budgets and retained reported costs. This
code-free choice interface is available for the later reciprocal N5 proof. -/
theorem r15LoopErased_no_uniform_choice (choose : List r15LoopEvent → Bool)
    (history : List r15LoopEvent) :
    ¬ (Tree.Eval (r15LoopCapability (choose history)) r15LoopTarget (gtBool false) ∧
       Tree.Eval (r15LoopCapability (choose history)) r15LoopTarget (gtBool true)) := by
  rintro ⟨h0,h1⟩
  have he := Tree.Eval.det h0 h1
  cases he

theorem r15LoopErased_no_history_policy (choose : List r15LoopEvent → Bool)
    (fuel : Nat) (s : Tree) (history : List r15LoopEvent) :
    ¬ (Tree.Eval
        (r15LoopCapability (choose (r15LoopRun (r15LoopExample true)
          (r15LoopExampleReceive true false) fuel s history).history))
        r15LoopTarget (gtBool false) ∧
       Tree.Eval
        (r15LoopCapability (choose (r15LoopRun (r15LoopExample true)
          (r15LoopExampleReceive true true) fuel s history).history))
        r15LoopTarget (gtBool true)) := by
  rw [r15LoopErased_history fuel s history]
  exact r15LoopErased_no_uniform_choice choose _

end Gat
end TreeCalculus
