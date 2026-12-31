/-
# Inhabited arena and explicit cached-probe boundary controls

The whole-client class contains actual self-cooperators and their actual
exploitation; its negative theorem is not an empty-domain statement. A
separate one-rule constant program matches a cached self result but cannot
realize the policy that CHARGES a sequential self probe. Thus output matching
alone cannot transfer the old charge theorem to a cheaper cached semantics.

Not proved here. The cached control is a precise mismatch of two declared
cost interfaces, not an implemented shared/parallel cache or a physical
speedup. Randomized grounding, richer schedulers and asymmetric equilibrium
classification still require new operational interfaces and targets.
-/
import TreeCalculus.GatAdaptivePushArena

namespace TreeCalculus
namespace Gat

def gapConstantSpec (answer : Tree) : r15LoopSpec where
  budget := .lit .leaf
  view := .var 0
  next := .var 1
  halt := .lit (.stem .leaf)
  output := .lit answer

theorem gapConstant_source (answer Y A s : Tree) (fuel : Nat) :
    (r15LoopSource (gapConstantSpec answer) Y A fuel s).value = answer := by
  cases fuel <;>
    simp only [r15LoopSource,r15LoopRun,r15LoopFinish,r15LoopOutput,r15LoopHalt,
      gapConstantSpec,gac14DataEval]

theorem gapConstant_native (answer s Y : Tree) (fuel : Nat) :
    Tree.EvalC (gapArena (gapConstantSpec answer) fuel s) Y answer
      (gapArenaCost (gapConstantSpec answer) fuel s Y) := by
  simpa only [gapConstant_source] using gapArena_forward (gapConstantSpec answer) fuel s Y

/-- Actual inhabitants with arbitrary finite loop bounds and public memory;
self-cooperation is derived before the exploiter theorem is applied. -/
theorem gapWholeClient_exploited (s : Tree) (fuel : Nat) :
    let A := gapArena (gapConstantSpec Tree.tt) fuel s
    Tree.Eval A A Tree.tt ∧ Tree.Eval A garE Tree.tt ∧ Tree.Eval garE A Tree.ff := by
  have self := (gapConstant_native Tree.tt s (gapArena (gapConstantSpec Tree.tt) fuel s) fuel).eval
  obtain ⟨he,hd⟩ := gad_dilemma (gapArena_realizes (gapConstantSpec Tree.tt) fuel s) self
  exact ⟨self,he,hd⟩

def gapIdentitySpec : r15LoopSpec where
  budget := .lit (Tree.num 4)
  view := .var 0
  next := .var 0
  halt := .lit (.stem .leaf)
  output := .var 0

/-- The ACTUAL whole wrapper's output contains the very same literal whole
wrapper returned by its self-sensitive opponent. This is not an opponent
that ignores the supplied self, or merely a theorem about a chosen argument. -/
theorem gapWholeIdentity_native (s : Tree) :
    let A := gapArena gapIdentitySpec 1 s
    Tree.EvalC A garI (.fork A (Tree.num 4)) (gapArenaCost gapIdentitySpec 1 s garI) := by
  intro A
  have ho := gapIdentity_observe A 4 (by decide)
  have hs : (r15LoopSource gapIdentitySpec garI A 1 s).value = .fork A (Tree.num 4) := by
    change gac14ObsCode (gac14Observe 4 garI A) = .fork A (Tree.num 4)
    rw [ho]
    rfl
  rw [← hs]
  exact gapArena_forward gapIdentitySpec 1 s garI

/-- A cached correct value cannot be relabelled as a cost-adequate sequential
probe: the actual whole program costs 1, while that source probe charges 2. -/
theorem gapCached_probe_cost_control :
    Tree.EvalC gfbCB gfbCB Tree.tt 1 ∧
      gac14Observe 1 gfbCB gfbCB = some (Tree.tt,1) ∧
      gadExec gfbCB gfbCB (gadGS Tree.tt 1) Tree.tt 2 ∧
      ¬ gadRealizes gfbCB (gadGS Tree.tt 1) := by
  have hn : Tree.EvalC gfbCB gfbCB Tree.tt 1 := Tree.EvalC.k _ _
  have hp : gadExec gfbCB gfbCB (gadGS Tree.tt 1) Tree.tt 2 :=
    gadExec.hit (b := 1) (c := 0)
      (k := fun o => .stop (match o with | none => Tree.tt | some (r, _) => r))
      hn (Nat.le_refl 1) (gadExec.stop Tree.tt)
  refine ⟨hn,gac14Observe_hit.2 ⟨hn,by decide⟩,hp,?_⟩
  intro real
  obtain ⟨c,hc,hr⟩ := real.1 gfbCB Tree.tt 1 hn
  have he := (gapExec_det hr hp).2
  omega

end Gat
end TreeCalculus
