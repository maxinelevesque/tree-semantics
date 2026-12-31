/-
# A compiled program reaches two newly suspended S branches

**`Need.Example.reaches_suspended_branches`** exhibits three actual
interactions from `Need.compile (fork (stem leaf) leaf) leaf`: root demand,
fork application, and the new S dispatch. The resulting graph contains the
two distinct P agents made by `Need.ruleS`. `Need.Example.run` exposes all
three F3 event labels. This witnesses that the new compiler exercises the
suspending rule, rather than remaining in the old eager subsystem.

Not proved here. This finite prefix is not general call-by-need soundness,
and no claim about the final value or cost of arbitrary programs is made.
-/
import TreeCalculus.IxLazyEvents

namespace TreeCalculus.Ix.Lazy.Need.Example

/-- The function immediately selects the S-like triage rule. -/
def function : Tree := .fork (.stem .leaf) .leaf

/-- New-dispatcher compilation, with the argument leaf. -/
def start : Net needSig := compile function .leaf

/-- The translated D/P forcing rule starts the new A and retains the new D. -/
def force : Rule needSig := dispatchTranslation.rule (forceRule (.old .D))

/-- First graph, after root demand at base names zero and two. -/
def afterForce : Net needSig := fire start force (.base 0) (.base 2)

/-- Application of the input fork uses the new A/F scheme. -/
def applyFork : Rule needSig :=
  dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAF)

/-- Second graph, exposing T against the stored stem at base four. -/
def afterFork : Net needSig := fire afterForce applyFork Demand.application (.base 3)

/-- Canonical name of that T, created by the fork application. -/
def triage : Name := .made Demand.application (.base 3) 0

/-- Third graph, with the two new branch suspensions. -/
def afterS : Net needSig := fire afterFork ruleS triage (.base 4)

/-- The compiled root demand is an actual enabled principal pair. -/
theorem force_enabled : Enabled start force (.base 0) (.base 2) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩

/-- Forcing exposes an actual new A against the original function F. -/
theorem fork_enabled : Enabled afterForce applyFork Demand.application (.base 3) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩

/-- Fork application exposes an actual new T against the original stem. -/
theorem s_enabled : Enabled afterFork ruleS triage (.base 4) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩

/-- Three real events of the new dispatcher subsystem. -/
theorem run : Event.Run needTable start
    [(.base 0, .base 2), (Demand.application, .base 3), (triage, .base 4)] afterS :=
  .cons (.fire (by decide) force_enabled)
    (.cons (.fire (by decide) fork_enabled) (.cons (.fire (by decide) s_enabled) (.nil _)))

/-- Both suspended branches are reachable from a compiled program in three steps. -/
theorem reaches_suspended_branches :
    ∃ G p q, Steps needTable (compile function .leaf) 3 G ∧
      G.agents p = some (.old .P) ∧ G.agents q = some (.old .P) ∧ p ≠ q :=
  ⟨afterS, .made triage (.base 4) 1, .made triage (.base 4) 2, run.steps,
    fire_agents_created afterFork ruleS triage (.base 4) 1,
    fire_agents_created afterFork ruleS triage (.base 4) 2, by decide⟩

end TreeCalculus.Ix.Lazy.Need.Example
