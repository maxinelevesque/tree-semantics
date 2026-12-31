/-
# A unary whole-client wrapper for finite runtime policies

The session fuel and public initial data are fixed in the closed arena tree.
The SAME literal final tree is reconstructed inside its entry and passed to
every opponent. Output decoding is inside that tree, before the self wrapper.
Two-way operational adequacy and sequential probe-charge lower bounds are
derived before transferring the causal dilemma. Runtime memory and iteration
alone therefore do not escape it.

Not proved here. This wrapper has no admission/code/proof channel. A changing
external initial state is a different interface. Public views include exactly
the declared syntax; internal time, shared simulation and physical resources
are not silently added. No equilibrium or all-program classification.
-/
import TreeCalculus.GatAdaptivePushTrace

namespace TreeCalculus
namespace Gat

def gapProbeCharge (b : Nat) : Option (Tree × Nat) → Nat
  | none => b+1
  | some (_,j) => j+1

def gapCharge (p : r15LoopSpec) (Y A : Tree) : Nat → Tree → Nat
  | 0, _ => 0
  | fuel+1, s =>
    let b := r15LoopBudget p s
    let o := r15LoopReceive p Y A b
    gapProbeCharge b (gac14Observe b Y A) +
      match r15LoopHalt p o s with
      | .leaf => gapCharge p Y A fuel (r15LoopNext p o s)
      | _ => 0

def gapPolicy (p : r15LoopSpec) : Nat → Tree → gadPolicy
  | 0, s => .stop (r15LoopOutput p s)
  | fuel+1, s => .probe (r15LoopBudget p s) (fun raw =>
    let o := r15LoopView p raw
    let next := r15LoopNext p o s
    match r15LoopHalt p o s with
    | .leaf => gapPolicy p fuel next
    | _ => .stop (r15LoopOutput p next))

theorem gapPolicy_trace (p : r15LoopSpec) (Y A : Tree) : ∀ fuel s history,
    gadExec A Y (gapPolicy p fuel s)
      (r15LoopRun p (r15LoopReceive p Y A) fuel s history).value
      (gapCharge p Y A fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s history; exact .stop _
  | succ fuel ih =>
    intro s history
    let b := r15LoopBudget p s
    have rest : gadExec A Y
        ((fun raw =>
          let o := r15LoopView p raw
          let next := r15LoopNext p o s
          match r15LoopHalt p o s with
          | .leaf => gapPolicy p fuel next
          | _ => .stop (r15LoopOutput p next)) (gac14Observe b Y A))
        (r15LoopRun p (r15LoopReceive p Y A) (fuel+1) s history).value
        (match r15LoopHalt p (r15LoopReceive p Y A b) s with
        | .leaf => gapCharge p Y A fuel (r15LoopNext p (r15LoopReceive p Y A b) s)
        | _ => 0) := by
      change gadExec A Y
        (match r15LoopHalt p (r15LoopReceive p Y A b) s with
        | .leaf => gapPolicy p fuel (r15LoopNext p (r15LoopReceive p Y A b) s)
        | _ => .stop (r15LoopOutput p (r15LoopNext p (r15LoopReceive p Y A b) s)))
        (r15LoopRun p (r15LoopReceive p Y A) (fuel+1) s history).value _
      cases hh : r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s with
      | leaf =>
        simpa only [r15LoopRun, b, hh] using
          (ih (r15LoopNext p (r15LoopReceive p Y A b) s)
            (⟨b,r15LoopReceive p Y A b⟩ :: history))
      | stem t =>
        simpa only [r15LoopRun, b, hh, r15LoopFinish] using
          (gadExec.stop (A := A) (Y := Y) (r15LoopOutput p (r15LoopNext p (r15LoopReceive p Y A b) s)))
      | fork t u =>
        simpa only [r15LoopRun, b, hh, r15LoopFinish] using
          (gadExec.stop (A := A) (Y := Y) (r15LoopOutput p (r15LoopNext p (r15LoopReceive p Y A b) s)))
    cases ho : gac14Observe b Y A with
    | none =>
      rw [ho] at rest
      simpa only [gapPolicy, gapCharge, b, ho, gapProbeCharge] using
        gadExec.timeout (gac14Observe_none.1 ho) rest
    | some o =>
      rw [ho] at rest
      obtain ⟨hr,hb⟩ := gac14Observe_hit.1 ho
      simpa only [gapPolicy, gapCharge, b, ho, gapProbeCharge] using
        gadExec.hit hr hb rest

/-- Determinism at policy level retains exact sequential probe charges. -/
theorem gapExec_det {A Y : Tree} {p : gadPolicy} {r t : Tree} {c d : Nat}
    (h : gadExec A Y p r c) (other : gadExec A Y p t d) : r = t ∧ c = d := by
  induction h generalizing t d with
  | stop r => cases other; exact ⟨rfl,rfl⟩
  | hit hr hb rest ih =>
    cases other with
    | hit ht hd next =>
      obtain ⟨er,ec⟩ := Tree.EvalC.det hr ht
      subst er
      subst ec
      obtain ⟨rr,cc⟩ := ih next
      exact ⟨rr,by omega⟩
    | timeout ht next => have := ht _ _ hr; omega
  | timeout ht rest ih =>
    cases other with
    | hit hr hb next => have := ht _ _ hr; omega
    | timeout hu next =>
      obtain ⟨rr,cc⟩ := ih next
      exact ⟨rr,by omega⟩

theorem gapPolicy_reverse (p : r15LoopSpec) (Y A : Tree) (fuel : Nat) (s : Tree)
    {r : Tree} {c : Nat} (h : gadExec A Y (gapPolicy p fuel s) r c) :
    r = (r15LoopSource p Y A fuel s).value ∧ c = gapCharge p Y A fuel s :=
  gapExec_det h (gapPolicy_trace p Y A fuel s [])

theorem gapProbeCharge_le (b : Nat) (Y A : Tree) :
    gapProbeCharge b (gac14Observe b Y A) ≤ r15LoopSimW b Y A := by
  obtain ⟨k,hm,_⟩ := r15LoopSim_run b Y A
  cases ho : gac14Observe b Y A with
  | none =>
    obtain ⟨l,N,hr,hl,_⟩ := gac14Sim_timeout A Y b (gac14Observe_none.1 ho)
    have eq := (Tree.EvalC.det (Tree.gcSim hr) (Tree.gcSim hm)).2
    simp only [gapProbeCharge]
    omega
  | some o =>
    obtain ⟨hr,hb⟩ := gac14Observe_hit.1 ho
    obtain ⟨l,N,hs,hl,_⟩ := gac14Sim_hit hr hb
    have eq := (Tree.EvalC.det (Tree.gcSim hs) (Tree.gcSim hm)).2
    simp only [gapProbeCharge]
    omega

theorem gapCharge_le (p : r15LoopSpec) (Y A : Tree) : ∀ fuel s,
    gapCharge p Y A fuel s ≤ r15LoopW p Y A fuel s := by
  intro fuel
  induction fuel with
  | zero => intro s; simp only [gapCharge]; omega
  | succ fuel ih =>
    intro s
    have hp : gapProbeCharge (r15LoopBudget p s)
        (gac14Observe (r15LoopBudget p s) Y A) ≤ r15LoopCommonW p Y A s := by
      have h := gapProbeCharge_le (r15LoopBudget p s) Y A
      dsimp only [r15LoopCommonW]
      omega
    have hi := ih (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s)
    change gapProbeCharge (r15LoopBudget p s) (gac14Observe (r15LoopBudget p s) Y A) +
        (match r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s with
        | .leaf => gapCharge p Y A fuel (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s)
        | _ => 0) ≤
      r15LoopCommonW p Y A s +
        r15LoopDataW p.halt (r15LoopTwo 1 12)
          (r15LoopPairStore (r15LoopReceive p Y A (r15LoopBudget p s)) s) +
        (match r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s with
        | .leaf => 795 + r15LoopW p Y A fuel
            (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s)
        | .stem _ => 490 + r15LoopDataW p.output (r15LoopOne 1)
            (r15LoopStore (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s))
        | .fork _ _ => 841 + r15LoopDataW p.output (r15LoopOne 2)
            (r15LoopStore (r15LoopNext p (r15LoopReceive p Y A (r15LoopBudget p s)) s)))
    cases hh : r15LoopHalt p (r15LoopReceive p Y A (r15LoopBudget p s)) s with
    | leaf =>
      simp only []
      exact Nat.le_trans (Nat.add_le_add hp hi) (by omega)
    | stem t => simp only []; omega
    | fork t u => simp only []; omega

/-- Function 9 decodes the selected output INSIDE final self. -/
def gapArenaMain (p : r15LoopSpec) (fuel : Nat) (s : Tree) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.stem (gac14SelfFO (.var 0))) .leaf
      (.case (.call 7 (r15LoopPackFO (gac14Lit s) (gac14Lit (Tree.num fuel))
        .leaf (.var 0) (.var 2))) .leaf .leaf
        (.case (.var 0) .leaf .leaf (.var 1))) .leaf)

def gapArenaProg (p : r15LoopSpec) (fuel : Nat) (s : Tree) : List Tree.FO :=
  r15LoopProg p ++ [gapArenaMain p fuel s]

def gapArenaEntry (p : r15LoopSpec) (fuel : Nat) (s : Tree) : Tree :=
  Tree.fxEntry (gapArenaProg p fuel s) 9

def gapArena (p : r15LoopSpec) (fuel : Nat) (s : Tree) : Tree :=
  gfbSelf (gac14W (gapArenaEntry p fuel s))

def gapArenaCost (p : r15LoopSpec) (fuel : Nat) (s Y : Tree) : Nat :=
  r15LoopW p Y (gapArena p fuel s) fuel s + gac14LitW s +
    gac14LitW (Tree.num fuel) + 1924

/-- No assumed `gadRealizes`: literal self, execution and exact cost are
constructed directly from the existing recursive loop derivation. -/
theorem gapArena_forward (p : r15LoopSpec) (fuel : Nat) (s Y : Tree) :
    Tree.EvalC (gapArena p fuel s) Y
      (r15LoopSource p Y (gapArena p fuel s) fuel s).value
      (gapArenaCost p fuel s Y) := by
  let P := gapArenaProg p fuel s
  let W := gac14W (gapArenaEntry p fuel s)
  let A := gapArena p fuel s
  obtain ⟨kl,hl⟩ := r15LoopLoop_run p Y A fuel s []
  have hl' := gac14Run_append hl [gapArenaMain p fuel s]
  obtain ⟨ks,hs⟩ := gac14Self_run P W Y (.fork Y W)
  obtain ⟨kt,ht⟩ := gac14Lit_run P [A,W,Y,.fork Y W] s
  obtain ⟨kf,hf⟩ := gac14Lit_run P [A,W,Y,.fork Y W] (Tree.num fuel)
  have hc := Tree.gcRunC.call
    (Tree.gcRunC.fork ht (Tree.gcRunC.fork hf
      (Tree.gcRunC.fork Tree.gcRunC.leaf
        (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) rfl)
          (Tree.gcRunC.var (i := 2) rfl)))))
    (show P[7]? = some (r15LoopLoopFO p) from rfl) hl'
  have hd := Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf) hc
    (Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf) (Tree.gcRunC.var (i := 0) rfl)
      (Tree.gcRunC.var (i := 1) rfl))
  obtain ⟨k,hm⟩ := garMk (Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf) (Tree.gcRunC.var (i := 0) rfl)
    (Tree.gcRunC.caseStem (e0 := .leaf) (e2 := .leaf) (Tree.gcRunC.stem hs) hd))
    (show _ =
      r15LoopW p Y A fuel s + gac14LitW s + gac14LitW (Tree.num fuel)+1858 by omega)
  have he := gcEntry_sim (f := 9) (body := gapArenaMain p fuel s)
    (show P[9]? = some (gapArenaMain p fuel s) from rfl) hm
  exact (gac14Engine_run he).cast (by simp only [gapArenaCost,A])

theorem gapArena_reverse {p : r15LoopSpec} {fuel : Nat} {s Y r : Tree} {n : Nat}
    (h : Tree.EvalC (gapArena p fuel s) Y r n) :
    r = (r15LoopSource p Y (gapArena p fuel s) fuel s).value ∧
      n = gapArenaCost p fuel s Y := Tree.EvalC.det h (gapArena_forward p fuel s Y)

theorem gapArena_realizes (p : r15LoopSpec) (fuel : Nat) (s : Tree) :
    gadRealizes (gapArena p fuel s) (gapPolicy p fuel s) := by
  constructor
  · intro Y r n h
    obtain ⟨er,en⟩ := gapArena_reverse h
    refine ⟨gapCharge p Y (gapArena p fuel s) fuel s, ?_, ?_⟩
    · have hc := gapCharge_le p Y (gapArena p fuel s) fuel s
      rw [en]
      unfold gapArenaCost
      omega
    · rw [er]
      exact gapPolicy_trace p Y (gapArena p fuel s) fuel s []
  · intro Y r c h
    obtain ⟨er,_⟩ := gapPolicy_reverse p Y (gapArena p fuel s) fuel s h
    rw [er]
    exact (gapArena_forward p fuel s Y).eval

theorem gapArena_not_both (p : r15LoopSpec) (fuel : Nat) (s : Tree) :
    ¬ (Tree.Eval (gapArena p fuel s) (gapArena p fuel s) Tree.tt ∧
      ∀ Y, Tree.Eval (gapArena p fuel s) Y Tree.tt →
        Tree.Eval Y (gapArena p fuel s) Tree.tt) :=
  gad_not_both (gapArena_realizes p fuel s)

/-- A self-sensitive opponent receives precisely the final unary client. -/
theorem gapArena_identity_probe (p : r15LoopSpec) (fuel : Nat) (s : Tree) :
    gac14Observe 4 garI (gapArena p fuel s) = some (gapArena p fuel s,4) :=
  gapIdentity_observe _ 4 (by decide)

end Gat
end TreeCalculus
