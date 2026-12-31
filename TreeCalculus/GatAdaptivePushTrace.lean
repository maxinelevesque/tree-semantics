/-
# Reached-query accessibility and literal identity controls

Agreement is required only at the queries reached by the first execution.
The induction derives identical budgets, views, next states, halt decisions,
outputs and retained histories. Initial state and prior history are shared
explicitly. Neither internal interpreter work nor physical time is observed.

Not proved here. This does not identify the old inner controller with an
outer client. The identity opponent below detects exactly that distinction.
No timing invariance, admission, physical resource or equilibrium claim.
-/
import TreeCalculus.GatAdaptiveLoop15Examples

namespace TreeCalculus
namespace Gat

structure gapTick where
  before : Tree
  budget : Nat
  received : Tree
  after : Tree
  halt : Tree
  deriving DecidableEq

def gapTickAt (p : r15LoopSpec) (receive : Nat → Tree) (s : Tree) : gapTick :=
  let b := r15LoopBudget p s
  let o := receive b
  ⟨s,b,o,r15LoopNext p o s,r15LoopHalt p o s⟩

def gapTrace (p : r15LoopSpec) (receive : Nat → Tree) : Nat → Tree → List gapTick
  | 0, _ => []
  | fuel+1, s =>
    let e := gapTickAt p receive s
    e :: match e.halt with
      | .leaf => gapTrace p receive fuel e.after
      | _ => []

/-- One-sided, trace-local condition. It mentions no unreachable query. -/
def gapReached (p : r15LoopSpec) (receive other : Nat → Tree) : Nat → Tree → Prop
  | 0, _ => True
  | fuel+1, s =>
    receive (r15LoopBudget p s) = other (r15LoopBudget p s) ∧
      match r15LoopHalt p (receive (r15LoopBudget p s)) s with
      | .leaf => gapReached p receive other fuel
          (r15LoopNext p (receive (r15LoopBudget p s)) s)
      | _ => True

theorem gapReached_all (p : r15LoopSpec) {receive other : Nat → Tree}
    (h : ∀ b, receive b = other b) : ∀ fuel s, gapReached p receive other fuel s := by
  intro fuel
  induction fuel with
  | zero => intro s; trivial
  | succ fuel ih =>
    intro s
    refine ⟨h _, ?_⟩
    cases r15LoopHalt p (receive (r15LoopBudget p s)) s <;> simp_all []

theorem gapReached_tick (p : r15LoopSpec) {receive other : Nat → Tree}
    {fuel : Nat} {s : Tree} (h : gapReached p receive other (fuel+1) s) :
    gapTickAt p receive s = gapTickAt p other s := by
  simp only [gapReached] at h
  simp only [gapTickAt, h.1]

/-- Trace equality includes every intermediate next budget/state/halt. -/
theorem gapReached_accessible (p : r15LoopSpec) {receive other : Nat → Tree} :
    ∀ fuel s, gapReached p receive other fuel s →
      gapTrace p receive fuel s = gapTrace p other fuel s ∧
      ∀ history, r15LoopRun p receive fuel s history =
        r15LoopRun p other fuel s history := by
  intro fuel
  induction fuel with
  | zero => intro s _; exact ⟨rfl, fun _ => rfl⟩
  | succ fuel ih =>
    intro s h
    have he := gapReached_tick p h
    have hv := h.1
    cases hh : r15LoopHalt p (receive (r15LoopBudget p s)) s with
    | leaf =>
      have ht : gapReached p receive other fuel
          (r15LoopNext p (receive (r15LoopBudget p s)) s) := by
        simpa only [gapReached, hh] using h.2
      obtain ⟨tr, run⟩ := ih _ ht
      constructor
      · simp only [gapTrace, gapTickAt, ← hv, hh]
        exact congrArg (List.cons _) tr
      · intro history
        simpa only [r15LoopRun, ← hv, hh] using
          run (⟨r15LoopBudget p s, receive (r15LoopBudget p s)⟩ :: history)
    | stem a =>
      constructor
      · simp only [gapTrace, gapTickAt, ← hv, hh]
      · intro history; simp only [r15LoopRun, ← hv, hh]
    | fork a b =>
      constructor
      · simp only [gapTrace, gapTickAt, ← hv, hh]
      · intro history; simp only [r15LoopRun, ← hv, hh]

theorem gapCompiled_accessible (p : r15LoopSpec) (Y Z s : Tree) (fuel : Nat)
    (h : gapReached p (r15LoopReceive p Y (r15LoopCompile p))
      (r15LoopReceive p Z (r15LoopCompile p)) fuel s)
    {r t : Tree} {n m : Nat}
    (hy : Tree.EvalC (r15LoopCompile p) (r15LoopInput Y fuel s) r n)
    (hz : Tree.EvalC (r15LoopCompile p) (r15LoopInput Z fuel s) t m) : r = t := by
  have he := (gapReached_accessible p fuel s h).2 []
  exact (r15LoopReverse hy).1.trans
    ((congrArg r15LoopAnswerCode he).trans (r15LoopReverse hz).1.symm)

/-- The literal identity opponent returns the supplied client at cost four.
Equal costs therefore do not conceal an inner/whole-client mismatch. -/
theorem gapIdentity_observe (A : Tree) (b : Nat) (hb : 4 ≤ b) :
    gac14Observe b garI A = some (A,4) :=
  gac14Observe_hit.2 ⟨garI_run A,hb⟩

theorem gapIdentity_distinguishes {inner whole : Tree} (hne : inner ≠ whole) :
    gac14Observe 4 garI inner ≠ gac14Observe 4 garI whole := by
  rw [gapIdentity_observe inner 4 (by decide), gapIdentity_observe whole 4 (by decide)]
  intro h
  exact hne (congrArg Prod.fst (Option.some.inj h))

theorem gapInner_ne_outer (p : r15LoopSpec) (use : Tree) :
    r15LoopCompile p ≠ gfbComp use (r15LoopCompile p) := by
  intro h
  have hl := (Tree.fork.inj h).1
  have hw := Tree.stem.inj hl
  have hr := (Tree.fork.inj h).2
  have he := (Tree.fork.inj hr).1
  cases he

theorem gapOldClient_identity_control :
    gac14Observe 4 garI (r15LoopCompile (r15LoopExample false)) ≠
      gac14Observe 4 garI r15LoopRepairedClient :=
  gapIdentity_distinguishes (gapInner_ne_outer _ _)

end Gat
end TreeCalculus
