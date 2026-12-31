/-
# Three dispatch burns per completed LTC net contraction

`forkPulse` counts application/fork events starting the three-stage source
dispatcher. A pending dispatch has stage weight two, and a second-level
consumer has weight one. **`compiled_burns`** proves that any labelled run
from raw compilation to an exact value output burns three nodes per such
event. **`compiled_size_law`** therefore has the same uniform-three form as
LTC's source law [disp], `disp-ic.md` §3.1.
**`StrictCharges.dispatch_comparison`** isolates the source/net comparison
as three times the discrepancy of source and net contraction counts.

Not proved here. Net contraction counts are not identified with the source
count, and separate copy/erase pulse equality remains unproved. The strict
source evaluates both operands and its counted run includes that work; no
short-circuit discrepancy of the tree-calculus `EvalT` kind is asserted.
-/
import TreeCalculus.LtcNetSoundSize

namespace TreeCalculus.Ltc.Interaction

/-- A net source contraction begins at application/fork [disp]. -/
def forkPulse (r : Ix.Rule signature) : Nat :=
  match r.left, r.right with
  | .app, .fork => 1
  | _, _ => 0

/-- Remaining dispatch work, excluding resource propagation and RHS evaluation. -/
def stageWeight : signature.Kind → Int
  | .dispatch => 2
  | .onLeaf | .onStem | .onFork => 1
  | _ => 0

private theorem stage_increment : ∀ r ∈ table,
    Ix.Ledger.increment stageWeight r + (burn r : Int) = 3 * (forkPulse r : Int) := by
  decide

private theorem pattern_stage (p : Pattern) (out : Ix.Port) (next : Nat) :
    ((buildPattern p out next).1.map (fun c => stageWeight c.2)).sum = 0 := by
  induction p generalizing out next with
  | node => rfl
  | var i => rfl
  | app f x ihf ihx =>
    simp only [buildPattern, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    rw [ihf, ihx]
    rfl

private theorem compile_stage (t : Tm) : Ix.Ledger.count stageWeight (compile t) = 0 := by
  have h := graph_count stageWeight (compilePattern (termPattern t) 0) (compile_cells_nodup t)
  exact h.trans (pattern_stage (termPattern t) (.free 0) 0)

private theorem zeros_sum (ns : List Ix.Name) :
    (ns.map (fun _ => (0 : Int))).sum = 0 := by
  induction ns with
  | nil => rfl
  | cons a ns ih => simp only [List.map_cons, List.sum_cons, Int.zero_add, ih]

private theorem output_stage {G : Ix.Net signature} {w : Tree} (ho : Output G w) :
    Ix.Ledger.count stageWeight G = 0 := by
  obtain ⟨ns, hr, hs, _, _⟩ := ho
  rw [Ix.Ledger.count_eq _ ⟨hr.distinct, hs⟩]
  unfold Ix.Ledger.total
  have hm : ns.map (fun a => Ix.Ledger.cellWeight stageWeight (G.agents a)) =
      ns.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨k, hk, hp⟩ := hr.shape.kinds a ha
    rw [hk]
    rcases hp with rfl | rfl | rfl <;> rfl
  rw [hm]
  exact zeros_sum ns

private theorem trace_stage {N G : Ix.Net signature} {rs : List (Ix.Rule signature)} {l : Nat}
    (hw : Ix.WF N) (h : Ix.Ledger.Run table N rs l G) :
    Ix.Ledger.count stageWeight G + ((rs.map burn).sum : Int) =
      Ix.Ledger.count stageWeight N + 3 * ((rs.map forkPulse).sum : Int) := by
  induction h with
  | refl => simp
  | step hr ha hb hj ho ht ih =>
    have step := Ix.Step.fire hr ha hb hj ho
    have count := Ix.Ledger.fire_count stageWeight hw ha hb
      (Ix.ActivePair.ne hw.wiring ⟨by rw [ha]; rfl, by rw [hb]; rfl, hj⟩)
    have rule := stage_increment _ hr
    have tail := ih (step.wf table_wellFormed hw)
    unfold Ix.Ledger.increment at rule
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

/-- All completed three-stage dispatches burn exactly three nodes [disp]. -/
theorem compiled_burns {t : Tm} {w : Tree} {G : Ix.Net signature}
    {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table (compile t) rs l G) (ho : Output G w) :
    (rs.map burn).sum = 3 * (rs.map forkPulse).sum := by
  have ht := trace_stage (compile_wf _) h
  rw [compile_stage, output_stage ho] at ht
  omega

/-- Actual compiled runs satisfy a uniform-three interaction-net size law [disp]. -/
theorem compiled_size_law {t : Tm} {w : Tree} {G : Ix.Net signature}
    {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table (compile t) rs l G) (ho : Output G w) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) =
      3 * ((rs.map forkPulse).sum : Int) + (Ix.Region.volume w : Int) - (size t : Int) := by
  have hs := compiled_trace_size_law h ho
  rw [compiled_burns h ho] at hs
  omega

/-- The remaining signed source/net volume comparison is exactly dispatch count [disp]. -/
theorem StrictCharges.dispatch_comparison {t v : Tm} {s c d q : Nat}
    (he : StrictCharges t v s c d q) {G : Ix.Net signature}
    {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table (compile t) rs l G) (hn : Ix.Normal table G) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) -
        ((c : Int) - (d : Int)) = 3 * (((rs.map forkPulse).sum : Int) - (s : Int)) := by
  obtain ⟨F, hs, ho, hf, _⟩ := he.sound
  have eq := (finishing_unique (compile_wf _) hs hf h.steps hn).2
  subst G
  have cmp := he.pulse_comparison h hn
  rw [compiled_burns h ho] at cmp
  omega

end TreeCalculus.Ltc.Interaction
