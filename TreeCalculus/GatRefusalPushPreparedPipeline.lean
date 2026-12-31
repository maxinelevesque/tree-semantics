/-
# Preparation, frozen assembly, and validation of one identical output

The pipeline consumes the minimal four-field seed.
It executes the newly compiled preparation, the byte-frozen assembler, then
the unchanged recursive checker with an actually constructed (Ax,t) input.
Every composition call is charged. The theorem uses the same t throughout.

Not proved here: physical input/output copying, heap allocation, original-S1
refusal, arbitrary payload polynomiality, or runtime within proof-storage m/k.
-/
import TreeCalculus.GatRefusalPushPrepareCost
import TreeCalculus.GatFairBot

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Two additional EvalC rules pay actual composition, including K application. -/
theorem grpCompose_runs {f g x y z : Tree} {nf ng : Nat}
    (hf : Tree.EvalC f x y nf) (hg : Tree.EvalC g y z ng) :
    Tree.EvalC (gfbComp g f) x z (nf+ng+2) :=
  Tree.EvalC.cast (Tree.EvalC.s (Tree.EvalC.k g x) hf hg) (by omega)

def grpCompleteProducer : Tree := gfbComp grpProducer grpPreparer

def grpCompleteOutput (seed : Tree) : Tree := grpProduce (grpPrepare seed)

def grpCompleteRuntime (seed : Tree) : Nat :=
  grpPreparationRuntime seed+grpProducerRuntime+2

/-- The actual supplied Ax is paired with the ACTUAL produced t in one stem
application; this is not a checker invocation on a different certificate. -/
def grpValidatorWithAx (Ax : Tree) : Tree := gfbComp r15RefRecursiveChecker (.stem Ax)

def grpPreparedPipeline (Ax : Tree) : Tree :=
  gfbComp (grpValidatorWithAx Ax) grpCompleteProducer

def grpPreparedRuntime (Ax seed : Tree) : Nat :=
  grpPreparationRuntime seed+grpProducerRuntime+
    grpRecursiveRuntime Ax (grpCompleteOutput seed)+7

theorem grpComplete_eval (seed : Tree) : ∃ n,
    Tree.EvalC grpCompleteProducer seed (grpCompleteOutput seed) n ∧
      n ≤ grpCompleteRuntime seed := by
  obtain ⟨np, hp, hbp⟩ := grpPrepare_eval seed
  obtain ⟨na, ha, hba⟩ := grpProduce_eval (grpPrepare seed)
  refine ⟨np+na+2, grpCompose_runs hp ha, ?_⟩
  unfold grpCompleteRuntime
  omega

theorem grpComplete_runtime {seed t : Tree} {n : Nat}
    (h : Tree.EvalC grpCompleteProducer seed t n) :
    t = grpCompleteOutput seed ∧ n ≤ grpCompleteRuntime seed := by
  obtain ⟨j, hj, hb⟩ := grpComplete_eval seed
  obtain ⟨he, hn⟩ := Tree.EvalC.det h hj
  exact ⟨he, by omega⟩

theorem grpCompleteOutput_eq (mN kN psi h : Tree) :
    grpCompleteOutput (grpPreparationSeed mN kN psi h) =
      grpLobOutput (gpwVal mN) (gpwVal kN) psi h := by
  rw [grpCompleteOutput, grpPrepare_eq]
  rfl

/-- Total execution of the complete pipeline, including failing checker outputs. -/
theorem grpPreparedPipeline_eval (Ax seed : Tree) : ∃ n,
    Tree.EvalC (grpPreparedPipeline Ax) seed
      (r15RefRecursive Ax (grpCompleteOutput seed)) n ∧ n ≤ grpPreparedRuntime Ax seed := by
  obtain ⟨np, hp, hbp⟩ := grpComplete_eval seed
  obtain ⟨nv, hv, hbv⟩ := grpRecursive_eval Ax (grpCompleteOutput seed)
  have hpack : Tree.EvalC (.stem Ax) (grpCompleteOutput seed)
      (.fork Ax (grpCompleteOutput seed)) 1 := .stem Ax _
  have hval := grpCompose_runs hpack hv
  have hrun := grpCompose_runs hp hval
  refine ⟨_, hrun, ?_⟩
  unfold grpPreparedRuntime grpCompleteRuntime at *
  omega

theorem grpPreparedPipeline_accept_iff (Ax seed psi : Tree) :
    (∃ n, Tree.EvalC (grpPreparedPipeline Ax) seed (.stem psi) n) ↔
      grc14DagTreeCheck Ax (grpCompleteOutput seed) = some psi := by
  obtain ⟨j, hj, _⟩ := grpPreparedPipeline_eval Ax seed
  constructor
  · rintro ⟨n, hn⟩
    exact (grpNative_iff _ _ _).1 (Tree.EvalC.det hn hj).1.symm
  · intro ht
    exact ⟨j, by rw [(grpNative_iff _ _ _).2 ht] at hj; exact hj⟩

/-- Meaning of the actual produced-and-validated sentence uses the shared
checker's OWN boxes and its explicit axiom-truth premise. No old-box semantic
translation is smuggled into the construction/validation composition. -/
theorem grpPreparedPipeline_true {Ax seed psi : Tree} {n : Nat}
    (hAx : grc14DagAxTrue Ax)
    (h : Tree.EvalC (grpPreparedPipeline Ax) seed (.stem psi) n) :
    grc14DagTrue Ax psi :=
  grc14DagTreeCheck_true hAx ((grpPreparedPipeline_accept_iff _ _ _).1 ⟨n, h⟩)

theorem grpPreparedPipeline_reject_iff (Ax seed : Tree) :
    (∃ n, Tree.EvalC (grpPreparedPipeline Ax) seed .leaf n ∧
      n ≤ grpPreparedRuntime Ax seed) ↔
      grc14DagTreeCheck Ax (grpCompleteOutput seed) = none := by
  obtain ⟨j, hj, hb⟩ := grpPreparedPipeline_eval Ax seed
  constructor
  · rintro ⟨n, hn, _⟩
    exact (grpNative_reject_iff _ _).1 (Tree.EvalC.det hn hj).1.symm
  · intro ht
    exact ⟨j, by rw [(grpNative_reject_iff _ _).2 ht] at hj; exact hj, hb⟩

/-- The same explicit t is prepared, assembled, accepted, size-bounded and
validated. Costs use actual returned counts, with EXACT +7 composition work.
Only the supplied hypothesis's ordinary check/size/window premises are used. -/
theorem grpPrepared_sameCertificate {Ax psi h mN kN : Tree}
    (hh : grc14DagTreeCheck Ax h = some (gpwImp (gpwBx (gpwVal kN) psi) psi))
    (hs : h.size ≤ gpwVal mN)
    (hw : gpwVal mN+1400*psi.size+1600*gpwB (gpwVal kN)+40000 ≤ gpwVal kN) :
    let seed := grpPreparationSeed mN kN psi h
    let input := grpLobInput (gpwVal mN) (gpwVal kN) psi h
    let t := grpLobOutput (gpwVal mN) (gpwVal kN) psi h
    grc14DagTreeCheck Ax t = some psi ∧
    t.size ≤ grpLobGrade (gpwVal mN) (gpwVal kN) psi ∧
    ∃ np na nv,
      Tree.EvalC grpPreparer seed input np ∧ np ≤ grpPreparationRuntime seed ∧
      Tree.EvalC grpProducer input t na ∧ na ≤ grpProducerRuntime ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) nv ∧
      nv ≤ grpRecursiveRuntime Ax t ∧
      Tree.EvalC grpCompleteProducer seed t (np+na+2) ∧
      Tree.EvalC (grpPreparedPipeline Ax) seed (.stem psi) (np+na+nv+7) ∧
      np+na+nv+7 ≤ grpPreparationRuntime seed+grpProducerRuntime+grpRecursiveRuntime Ax t+7 := by
  obtain ⟨ht, hsize, na, nv, ha, hba, hv, hbv⟩ := grpLob_sameOutput hh hs hw
  obtain ⟨np, hp, hbp⟩ := grpPrepare_sameInput mN kN psi h
  have hout : Tree.EvalC grpCompleteProducer (grpPreparationSeed mN kN psi h)
      (grpLobOutput (gpwVal mN) (gpwVal kN) psi h) (np+na+2) := grpCompose_runs hp ha
  have hpack : Tree.EvalC (.stem Ax) (grpLobOutput (gpwVal mN) (gpwVal kN) psi h)
      (.fork Ax (grpLobOutput (gpwVal mN) (gpwVal kN) psi h)) 1 := .stem Ax _
  have hval := grpCompose_runs hpack hv
  have hpipeline : Tree.EvalC (grpPreparedPipeline Ax) (grpPreparationSeed mN kN psi h)
      (.stem psi) (np+na+nv+7) :=
    Tree.EvalC.cast (grpCompose_runs hout hval) (by omega)
  exact ⟨ht, hsize, np, na, nv, hp, hbp, ha, hba, hv, hbv, hout, hpipeline, by omega⟩

end Gat
end TreeCalculus
