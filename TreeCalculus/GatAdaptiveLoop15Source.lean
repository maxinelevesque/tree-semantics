/-
# Runtime-bounded, observation-only state machines

One finite policy is iterated using an arbitrary runtime natural. Budgets are
computed from mutable public state. The receiver interface contains only a
budget and a received tree; a canonical observation includes the exact EvalC
cost, and timeout is a leaf. A view may erase the payload while retaining that
cost. Neither the policy nor history equivalence receives opponent code.

Not proved here. Compilation is in GatAdaptiveLoop15Runtime. Wall-clock time,
allocation and peak storage are not observations or costs of this source
machine. Reciprocal formation and actual imported external communication adapters are separate.
-/
import TreeCalculus.GatAdaptiveCompileRaw

namespace TreeCalculus
namespace Gat

structure r15LoopSpec where
  budget : gac14Data 1
  view : gac14Data 1
  next : gac14Data 2
  halt : gac14Data 2
  output : gac14Data 1

def r15LoopStore (s : Tree) : Fin 1 → Tree := gac14Push s gac14Empty

def r15LoopPairStore (o s : Tree) : Fin 2 → Tree :=
  gac14Push o (r15LoopStore s)

def r15LoopBudget (p : r15LoopSpec) (s : Tree) : Nat :=
  gac14Unary (gac14DataEval p.budget (r15LoopStore s))

def r15LoopView (p : r15LoopSpec) (o : Option (Tree × Nat)) : Tree :=
  gac14DataEval p.view (r15LoopStore (gac14ObsCode o))

def r15LoopNext (p : r15LoopSpec) (o s : Tree) : Tree :=
  gac14DataEval p.next (r15LoopPairStore o s)

def r15LoopHalt (p : r15LoopSpec) (o s : Tree) : Tree :=
  gac14DataEval p.halt (r15LoopPairStore o s)

def r15LoopOutput (p : r15LoopSpec) (s : Tree) : Tree :=
  gac14DataEval p.output (r15LoopStore s)

/-- The receiver sees budget and view, including reported rule cost if retained
by the view. Internal interpreter weight and raw code are not API fields. -/
structure r15LoopEvent where
  budget : Nat
  received : Tree
  deriving DecidableEq

def r15LoopHistory : List r15LoopEvent → Tree
  | [] => .leaf
  | e :: es => .fork (.fork (Tree.num e.budget) e.received) (r15LoopHistory es)

structure r15LoopAnswer where
  state : Tree
  value : Tree
  history : List r15LoopEvent
  deriving DecidableEq

def r15LoopAnswerCode (a : r15LoopAnswer) : Tree :=
  .fork a.state (.fork a.value (r15LoopHistory a.history))

theorem r15LoopHistory_injective : ∀ (xs ys : List r15LoopEvent),
    r15LoopHistory xs = r15LoopHistory ys → xs = ys
  | [], [], _ => rfl
  | [], _::_, h => by cases h
  | _::_, [], h => by cases h
  | x::xs, y::ys, h => by
    obtain ⟨he,ht⟩ := Tree.fork.inj h
    obtain ⟨hb,ho⟩ := Tree.fork.inj he
    have hn := Tree.num_injective x.budget y.budget hb
    have hx : x = y := by
      cases x
      cases y
      simp_all
    rw [hx, r15LoopHistory_injective xs ys ht]

theorem r15LoopAnswerCode_injective {a b : r15LoopAnswer}
    (h : r15LoopAnswerCode a = r15LoopAnswerCode b) : a = b := by
  obtain ⟨hs,hv⟩ := Tree.fork.inj h
  obtain ⟨ho,hh⟩ := Tree.fork.inj hv
  have ht := r15LoopHistory_injective a.history b.history hh
  cases a
  cases b
  simp_all

def r15LoopFinish (p : r15LoopSpec) (s : Tree) (history : List r15LoopEvent) :
    r15LoopAnswer := ⟨s, r15LoopOutput p s, history⟩

/-- Guarded total recursion, not syntax generation or compile-time unrolling.
Histories are retained newest first. A nonleaf halt result exits after the
current observation and state update; exhaustion never performs a probe. -/
def r15LoopRun (p : r15LoopSpec) (receive : Nat → Tree) :
    Nat → Tree → List r15LoopEvent → r15LoopAnswer
  | 0, s, history => r15LoopFinish p s history
  | fuel+1, s, history =>
    let b := r15LoopBudget p s
    let o := receive b
    let next := r15LoopNext p o s
    let history := ⟨b,o⟩ :: history
    match r15LoopHalt p o s with
    | .leaf => r15LoopRun p receive fuel next history
    | .stem _ => r15LoopFinish p next history
    | .fork _ _ => r15LoopFinish p next history

def r15LoopReceive (p : r15LoopSpec) (Y A : Tree) (b : Nat) : Tree :=
  r15LoopView p (gac14Observe b Y A)

def r15LoopSource (p : r15LoopSpec) (Y A : Tree) (fuel : Nat) (s : Tree) :
    r15LoopAnswer := r15LoopRun p (r15LoopReceive p Y A) fuel s []

theorem r15LoopRun_zero (p : r15LoopSpec) (receive : Nat → Tree)
    (s : Tree) (history : List r15LoopEvent) :
    r15LoopRun p receive 0 s history = r15LoopFinish p s history := rfl

/-- Accessibility is a property of the actual recursive policy. No code
equality, raw-code quotient or adequacy assumption is a premise. -/
theorem r15LoopRun_accessible (p : r15LoopSpec) {receive receive' : Nat → Tree}
    (h : ∀ b, receive b = receive' b) (fuel : Nat) (s : Tree)
    (history : List r15LoopEvent) :
    r15LoopRun p receive fuel s history = r15LoopRun p receive' fuel s history := by
  have he : receive = receive' := funext h
  rw [he]

theorem r15LoopRun_length (p : r15LoopSpec) (receive : Nat → Tree) :
    ∀ fuel s history,
    (r15LoopRun p receive fuel s history).history.length ≤ history.length + fuel := by
  intro fuel
  induction fuel with
  | zero => intro s history; simp [r15LoopRun, r15LoopFinish]
  | succ fuel ih =>
    intro s history
    cases hh : r15LoopHalt p (receive (r15LoopBudget p s)) s with
    | leaf =>
      have hi := ih (r15LoopNext p (receive (r15LoopBudget p s)) s)
        (⟨r15LoopBudget p s, receive (r15LoopBudget p s)⟩ :: history)
      simp only [r15LoopRun, hh]
      simp only [List.length_cons] at hi
      omega
    | stem a => simp [r15LoopRun, hh, r15LoopFinish]
    | fork a b => simp [r15LoopRun, hh, r15LoopFinish]

/-- Erase only payload, retaining successful cost and timeout status. -/
def r15LoopEraseData : gac14Data 1 :=
  .split (.var 0) (.lit .leaf) (.lit .leaf) (.fork (.lit .leaf) (.var 0))

@[simp] theorem r15LoopEraseData_none :
    gac14DataEval r15LoopEraseData (r15LoopStore .leaf) = .leaf := rfl

@[simp] theorem r15LoopEraseData_hit (r : Tree) (j : Nat) :
    gac14DataEval r15LoopEraseData
      (r15LoopStore (gac14ObsCode (some (r,j)))) = .fork .leaf (Tree.num j) := rfl

structure r15LoopRawSpec where
  budget : gac14RawData
  view : gac14RawData
  next : gac14RawData
  halt : gac14RawData
  output : gac14RawData

def r15LoopParse (p : r15LoopRawSpec) : Option r15LoopSpec := do
  let budget ← gac14ParseData p.budget 1
  let view ← gac14ParseData p.view 1
  let next ← gac14ParseData p.next 2
  let halt ← gac14ParseData p.halt 2
  let output ← gac14ParseData p.output 1
  some ⟨budget,view,next,halt,output⟩

def r15LoopErase (p : r15LoopSpec) : r15LoopRawSpec :=
  ⟨gac14EraseData p.budget, gac14EraseData p.view, gac14EraseData p.next,
    gac14EraseData p.halt, gac14EraseData p.output⟩

@[simp] theorem r15LoopParse_erase (p : r15LoopSpec) :
    r15LoopParse (r15LoopErase p) = some p := by
  cases p
  simp [r15LoopParse, r15LoopErase]

theorem r15LoopParse_sound {p : r15LoopRawSpec} {q : r15LoopSpec}
    (h : r15LoopParse p = some q) : r15LoopErase q = p := by
  cases p with
  | mk b v n hlt out =>
    cases hb : gac14ParseData b 1 with
    | none => simp [r15LoopParse, hb] at h
    | some b' =>
      cases hv : gac14ParseData v 1 with
      | none => simp [r15LoopParse, hb, hv] at h
      | some v' =>
        cases hn : gac14ParseData n 2 with
        | none => simp [r15LoopParse, hb, hv, hn] at h
        | some n' =>
          cases hh : gac14ParseData hlt 2 with
          | none => simp [r15LoopParse, hb, hv, hn, hh] at h
          | some h' =>
            cases ho : gac14ParseData out 1 with
            | none => simp [r15LoopParse, hb, hv, hn, hh, ho] at h
            | some o' =>
              simp [r15LoopParse, hb, hv, hn, hh, ho] at h
              subst q
              simp [r15LoopErase, gac14ParseData_sound b 1 b' hb,
                gac14ParseData_sound v 1 v' hv, gac14ParseData_sound n 2 n' hn,
                gac14ParseData_sound hlt 2 h' hh, gac14ParseData_sound out 1 o' ho]

theorem r15LoopParse_private_rejected (p : r15LoopRawSpec) (i : Nat) (hi : 1 ≤ i) :
    r15LoopParse {p with budget := .var i} = none := by
  simp [r15LoopParse, gac14ParseData_badVar 1 i hi]

end Gat
end TreeCalculus
