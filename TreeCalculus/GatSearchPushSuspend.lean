/-
# Explicit suspended first-order control for the actual reasoning program

Every FO expression, including recursive native checker calls, runs through
this deterministic continuation machine. A bounded run returns its actual
remaining control, environment and partial values. Resuming consumes that
returned state. Completed gcRunC derivations produce runs of this machine with
the SAME accumulated compiler weight and at most three control transitions per
FO node. The closed growing service is a substantive instance, with internal
construction, original checker, retained rows/results and changing queries.

Not proved here: arbitrary serialized checkpoint validation, suspension at each
individual compiled tree-rule cutpoint, a physical implementation of environment
or program lookup, machine allocation/live/peak bounds, or between-call persistent
strategic agents. Transition count, accumulated compiler weight and physical
work are distinct. Source-only pending a separately granted remote check.
-/
import TreeCalculus.GatSearchPushService

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

inductive gspKont where
  | done
  | stem : gspKont → gspKont
  | forkLeft : Tree.FO → List Tree → gspKont → gspKont
  | forkRight : Tree → gspKont → gspKont
  | branch : Tree.FO → Tree.FO → Tree.FO → List Tree → gspKont → gspKont
  | argument : Nat → gspKont → gspKont
  | returned : Nat → gspKont → gspKont

inductive gspControl where
  | eval : List Tree → Tree.FO → gspKont → gspControl
  | value : Tree → gspKont → gspControl
  | invalid

/-- Weights are the existing compiler weights, not physical per-transition
charges. Zero-weight control routing is still counted as a transition. -/
def gspSmallStep (P : List Tree.FO) : gspControl → Option (Nat × gspControl)
  | .eval env (.var i) K =>
    some (14*i+17,match env[i]? with | some t => .value t K | none => .invalid)
  | .eval _ .leaf K => some (1,.value .leaf K)
  | .eval env (.stem e) K => some (9,.eval env e (.stem K))
  | .eval env (.fork a b) K => some (17,.eval env a (.forkLeft b env K))
  | .eval env (.case e a b c) K => some (0,.eval env e (.branch a b c env K))
  | .eval env (.call f e) K => some (f+163,.eval env e (.argument f K))
  | .value t (.stem K) => some (0,.value (.stem t) K)
  | .value t (.forkLeft b env K) => some (0,.eval env b (.forkRight t K))
  | .value t (.forkRight s K) => some (0,.value (.fork s t) K)
  | .value .leaf (.branch a _ _ env K) => some (26,.eval env a K)
  | .value (.stem u) (.branch _ b _ env K) => some (130,.eval (u::env) b K)
  | .value (.fork u v) (.branch _ _ c env K) => some (425,.eval (v::u::env) c K)
  | .value t (.argument f K) => some (0,match P[f]? with
      | some body => .eval [t] body (.returned f K)
      | none => .invalid)
  | .value t (.returned _ K) => some (0,.value t K)
  | .value _ .done | .invalid => none

inductive gspSmallExec (P : List Tree.FO) : gspControl → Nat → Nat → gspControl → Prop where
  | refl (c) : gspSmallExec P c 0 0 c
  | cons {c d e t w v} : gspSmallStep P c=some (w,d) → gspSmallExec P d t v e →
      gspSmallExec P c (t+1) (w+v) e

theorem gspSmallExec_one {P : List Tree.FO} {c d : gspControl} {w : Nat}
    (h : gspSmallStep P c=some (w,d)) : gspSmallExec P c 1 w d := by
  simpa using gspSmallExec.cons h (gspSmallExec.refl d)

theorem gspSmallExec_trans {P : List Tree.FO} {c d e : gspControl} {t u w v : Nat}
    (h : gspSmallExec P c t w d) (g : gspSmallExec P d u v e) :
    gspSmallExec P c (t+u) (w+v) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using
      gspSmallExec.cons hs (ih g)

/-- Adequacy includes the original weighted execution; no correctness endpoint
for a suspended state is supplied by the caller. -/
theorem gspSmallExec_complete {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k w : Nat} (h : Tree.gcRunC P env e r k w) : ∀ K,
    ∃ t, gspSmallExec P (.eval env e K) t w (.value r K) ∧ t≤3*k := by
  induction h with
  | var hv =>
    intro K
    exact ⟨1,gspSmallExec_one (by simp only [gspSmallStep,hv]),by omega⟩
  | leaf => intro K; exact ⟨1,gspSmallExec_one rfl,by omega⟩
  | @stem env e r k w h ih =>
    intro K
    obtain ⟨t,ht,hb⟩ := ih (.stem K)
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_one (show gspSmallStep P (.eval env (.stem e) K)=
        some (9,.eval env e (.stem K)) from rfl)) ht)
      (gspSmallExec_one (show gspSmallStep P (.value r (.stem K))=some (0,.value (.stem r) K) from rfl))
    refine ⟨t+2,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs
  | @fork env a b s r k1 k2 w1 w2 ha hb ia ib =>
    intro K
    obtain ⟨t,ht,hbt⟩ := ia (.forkLeft b env K)
    obtain ⟨u,hu,hbu⟩ := ib (.forkRight s K)
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_trans (gspSmallExec_trans
        (gspSmallExec_one (show gspSmallStep P (.eval env (.fork a b) K)=
          some (17,.eval env a (.forkLeft b env K)) from rfl)) ht)
        (gspSmallExec_one (show gspSmallStep P (.value s (.forkLeft b env K))=
          some (0,.eval env b (.forkRight s K)) from rfl))) hu)
      (gspSmallExec_one (show gspSmallStep P (.value r (.forkRight s K))=
        some (0,.value (.fork s r) K) from rfl))
    refine ⟨t+u+3,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs
  | @caseLeaf env e a b c r k j w v he ha ie ia =>
    intro K
    obtain ⟨t,ht,hbt⟩ := ie (.branch a b c env K)
    obtain ⟨u,hu,hbu⟩ := ia K
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_trans (gspSmallExec_one
        (show gspSmallStep P (.eval env (.case e a b c) K)=
          some (0,.eval env e (.branch a b c env K)) from rfl)) ht)
      (gspSmallExec_one (show gspSmallStep P (.value .leaf (.branch a b c env K))=
        some (26,.eval env a K) from rfl))) hu
    refine ⟨t+u+2,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs
  | @caseStem env e a b c x r k j w v he hb ie ib =>
    intro K
    obtain ⟨t,ht,hbt⟩ := ie (.branch a b c env K)
    obtain ⟨u,hu,hbu⟩ := ib K
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_trans (gspSmallExec_one
        (show gspSmallStep P (.eval env (.case e a b c) K)=
          some (0,.eval env e (.branch a b c env K)) from rfl)) ht)
      (gspSmallExec_one (show gspSmallStep P (.value (.stem x) (.branch a b c env K))=
        some (130,.eval (x::env) b K) from rfl))) hu
    refine ⟨t+u+2,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs
  | @caseFork env e a b c x y r k j w v he hc ie ic =>
    intro K
    obtain ⟨t,ht,hbt⟩ := ie (.branch a b c env K)
    obtain ⟨u,hu,hbu⟩ := ic K
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_trans (gspSmallExec_one
        (show gspSmallStep P (.eval env (.case e a b c) K)=
          some (0,.eval env e (.branch a b c env K)) from rfl)) ht)
      (gspSmallExec_one (show gspSmallStep P (.value (.fork x y) (.branch a b c env K))=
        some (425,.eval (y::x::env) c K) from rfl))) hu
    refine ⟨t+u+2,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs
  | @call env f e a body r k j w v he hf hr ie ir =>
    intro K
    obtain ⟨t,ht,hbt⟩ := ie (.argument f K)
    obtain ⟨u,hu,hbu⟩ := ir (.returned f K)
    have hs := gspSmallExec_trans (gspSmallExec_trans
      (gspSmallExec_trans (gspSmallExec_trans
        (gspSmallExec_one (show gspSmallStep P (.eval env (.call f e) K)=
          some (f+163,.eval env e (.argument f K)) from rfl)) ht)
        (gspSmallExec_one (show gspSmallStep P (.value a (.argument f K))=
          some (0,.eval [a] body (.returned f K)) by simp only [gspSmallStep,hf]))) hu)
      (gspSmallExec_one (show gspSmallStep P (.value r (.returned f K))=
        some (0,.value r K) from rfl))
    refine ⟨t+u+3,?_,by omega⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using hs

def gspSmallRun (P : List Tree.FO) : Nat → gspControl → gspControl × Nat
  | 0,c => (c,0)
  | n+1,c => match gspSmallStep P c with
    | none => (c,0)
    | some (w,d) => let q := gspSmallRun P n d; (q.1,w+q.2)

theorem gspSmallRun_stuck (P : List Tree.FO) (c : gspControl) (h : gspSmallStep P c=none)
    (n : Nat) : gspSmallRun P n c=(c,0) := by
  cases n <;> simp only [gspSmallRun,h]

/-- Exact finite interruption/resumption law, including spent compiler weight.
The resumption state is the first run's actual returned control. -/
theorem gspSmallRun_resume (P : List Tree.FO) (a b : Nat) (c : gspControl) :
    gspSmallRun P (a+b) c =
      let p := gspSmallRun P a c
      let q := gspSmallRun P b p.1
      (q.1,p.2+q.2) := by
  induction a generalizing c with
  | zero => simp only [Nat.zero_add,gspSmallRun,Nat.zero_add]
  | succ a ih =>
    cases hs : gspSmallStep P c with
    | none => simp only [gspSmallRun_stuck P c hs,gspSmallRun,hs,Nat.zero_add]
    | some q =>
      obtain ⟨w,d⟩ := q
      simp only [Nat.succ_add,gspSmallRun,hs,ih,Nat.add_assoc]

theorem gspSmallExec_run {P : List Tree.FO} {c d : gspControl} {t w : Nat}
    (h : gspSmallExec P c t w d) : gspSmallRun P t c=(d,w) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => simp only [gspSmallRun,hs,ih]

theorem gspSmallRun_finished {P : List Tree.FO} {c : gspControl} {r : Tree} {t w : Nat}
    (h : gspSmallRun P t c=(.value r .done,w)) (more : Nat) :
    gspSmallRun P (t+more) c=(.value r .done,w) := by
  rw [gspSmallRun_resume,h]
  simp only [gspSmallRun_stuck P (.value r .done) rfl, Nat.add_zero]

def gspServiceControl (Ax : Tree) (rs : List (Option (Tree × Tree))) : gspControl :=
  .eval [gspServiceInput Ax rs] gspServiceEntryF .done

/-- A concrete reasoning-service instance. Native construction/checking and
compiler cost are for the SAME run; the source machine can stop within checks. -/
theorem gspService_suspendible (Ax : Tree) (rs : List (Option (Tree × Tree))) : ∃ t w,
    gspSmallRun gspServiceProgram t (gspServiceControl Ax rs)=
      (.value (gspServiceOutput Ax rs) .done,w) ∧
    t≤3*(gspServiceBudget Ax 0 rs+1000) ∧
    Tree.EvalC gspServiceT (gspServiceInput Ax rs) (gspServiceOutput Ax rs) (w+18) := by
  obtain ⟨k,w,hc,hk⟩ := (gspServiceEntry_run Ax rs).toRunC
  obtain ⟨t,ht,hb⟩ := gspSmallExec_complete hc .done
  exact ⟨t,w,gspSmallExec_run ht,by omega,
    gcEntry_sim (P := gspServiceProgram) (f := 48) (body := gspServiceEntryF) rfl hc⟩

/-- For every cut in a real internally initialized service run, enough later
control fuel completes from the actual returned suspended state. -/
theorem gspService_resume_complete (Ax : Tree) (rs : List (Option (Tree × Tree)))
    (cut : Nat) : ∃ extra,
    (gspSmallRun gspServiceProgram extra
      (gspSmallRun gspServiceProgram cut (gspServiceControl Ax rs)).1).1=
      .value (gspServiceOutput Ax rs) .done := by
  obtain ⟨t,w,hr,_,_⟩ := gspService_suspendible Ax rs
  have hf := gspSmallRun_finished hr cut
  have he : t+cut=cut+t := by omega
  rw [he,gspSmallRun_resume] at hf
  exact ⟨t,congrArg Prod.fst hf⟩

/-- A concrete proper cut inside the ORIGINAL checker, with its caller's
continuation retained. This is a helper run, not a free service preparation. -/
theorem gspSuspend_checker_cut : ∃ K w,
    gspSmallRun gspServiceProgram 21
      (.eval [.fork .leaf (Tree.encEnv [gpwPK .leaf .leaf])] gspCachePopulateF .done)=
      (.eval [.fork .leaf (.fork .leaf (gpwPK .leaf .leaf))] gpwChkF (.returned 10 K),w) := by
  exact ⟨_,_,rfl⟩

end Gat
end TreeCalculus
