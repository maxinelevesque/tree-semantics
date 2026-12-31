/-
# Executions for arbitrary finite chains of matched term-image requests

The next source signature is determined by the previous target. The tape
contains requests and judgement payloads only. No success certificates,
allowance tests, runtime bounds or intermediate states are inputs.
-/
import TreeCalculus.GatDescentPushSchedule
import TreeCalculus.GatDescentPushSymmClassify

set_option autoImplicit false
namespace TreeCalculus.Gat

structure n3pPlanChart (n : Nat) where
  u : Nat
  b : Nat
  laws : List (r15DescBinaryTerm (Fin u) (Fin b) n × r15DescBinaryTerm (Fin u) (Fin b) n)

variable {n : Nat}

def n3pPlanChart.pres (P : n3pPlanChart n) : Pres := n3pBPres P.u P.b n P.laws

structure n3pRequest (P : n3pPlanChart n) where
  dest : n3pPlanChart n
  unary : Fin P.u → Tm
  binary : Fin P.b → Tm
  task : Judgement

variable {P : n3pPlanChart n}

def n3pRequest.map (r : n3pRequest P) : GmMorph := n3pTIMorph r.unary r.binary P.laws
def n3pRequest.code (r : n3pRequest P) : Tree := n3pPReq r.dest.pres r.map

inductive n3pPlan : n3pPlanChart n → Type where
  | last {A : n3pPlanChart n} (r : n3pRequest A) : n3pPlan A
  | more {A : n3pPlanChart n} (r : n3pRequest A) (rs : n3pPlan r.dest) : n3pPlan A

def n3pPlan.head : n3pPlan P → n3pRequest P
  | .last r => r
  | .more r _ => r

def n3pPlan.after : {B : n3pPlanChart n} → n3pPlan B → Nat
  | _, .last _ => 0
  | _, .more _ rs => rs.after + 1

def n3pPlan.tail : {B : n3pPlanChart n} → n3pPlan B → Tree
  | _, .last _ => .leaf
  | _, .more _ rs => .fork (.fork rs.head.code (gtJ rs.head.task)) rs.tail

def n3pPlan.input (p : n3pPlan P) (s : Tree) : Tree :=
  .fork (.fork (.fork s p.head.code) (gtJ p.head.task)) p.tail

/-- Each flow is derived from the actual classifier. Only the successful
branch recurses, on its translated equation, derivation and remaining tokens. -/
theorem n3pPlan_trace (p : n3pPlan P) (t : Nat) (Γ : Ctx) (l r : Tm) (A : Srt) (d : Deriv) :
    ∃ o k, n3pScheduleTrace p.after
      (p.input (n3pIState n3pSYUseT P.pres (Tree.num t) (.tmEq Γ l r A) d)) o k := by
  induction p generalizing t Γ l r A d with
  | @last B q =>
    obtain ⟨_, _, h, _⟩ := n3pSKStep q.unary q.binary B.laws q.dest.laws t
      (J := .tmEq Γ l r A) (d := d) (by trivial) q.task
    exact ⟨_, _, .last (rest := .leaf) h⟩
  | @more B q rs ih =>
    obtain ⟨o, k, h, _, cases'⟩ := n3pSKStep q.unary q.binary B.laws q.dest.laws t
      (J := .tmEq Γ l r A) (d := d) (by trivial) q.task
    rcases cases' with ⟨_, ho⟩ | ⟨_, _, _, _, ho⟩ | ⟨_, t', ds, _, _, _, ho⟩
    · subst o
      exact ⟨_, _, .producer (n := rs.after) (rest := (n3pPlan.more q rs).tail) h⟩
    · subst o
      exact ⟨_, _, .installer (n := rs.after) (rest := (n3pPlan.more q rs).tail) h⟩
    · subst o
      obtain ⟨_, _, ht⟩ := ih t' (gmCtx q.map Γ) (gmTm q.map l) (gmTm q.map r) (gmSrt q.map A)
        (gmD B.pres q.dest.pres q.map ds (.tmEq Γ l r A) d)
      exact ⟨_, _, .step h ht⟩

/-- No trace or termination hypothesis. Neither a rejected request nor a
false task answer requires the caller to supply a continuation proof. -/
theorem n3pPlan_total (p : n3pPlan P) (t : Nat) (Γ : Ctx) (l r : Tm) (A : Srt) (d : Deriv) :
    let i := p.input (n3pIState n3pSYUseT P.pres (Tree.num t) (.tmEq Γ l r A) d)
    ∃ o k, n3pScheduleTrace p.after i o k ∧ Tree.EvalC (n3pSchedule p.after) i o k ∧
      ∀ y j, Tree.EvalC (n3pSchedule p.after) i y j → y = o ∧ j = k := by
  obtain ⟨o, k, h⟩ := n3pPlan_trace p t Γ l r A d
  exact ⟨o, k, h, n3pSchedule_exec h⟩

end TreeCalculus.Gat
