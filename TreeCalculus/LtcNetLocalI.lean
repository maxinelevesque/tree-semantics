/-
# Exact open local simulation: I

**`run`** gives an exact-length W1 run from the compiled left-hand pattern
to the independently compiled resource-aware right-hand pattern, with its
explicit creation-name supply. **`normal`** says that the result has no active
principal pair. Every intermediate step is checked as a complete named graph,
including all wiring, coverage, ancestry and loop data.

The source I rule is LTC V5 [disp], `disp-ic.md` §3.1, disp commit
`26e2509` (Python prototypes only). The interaction table is our own design.

Not proved here. Substitution of arbitrary regions for the free ports and
strict evaluation soundness are not established by this open local run.
-/
import TreeCalculus.LtcNetAccount

namespace TreeCalculus.Ltc.Interaction.LocalI

private def n0 : Ix.Name := .made (.base 2) (.base 3) 0
private def n1 : Ix.Name := .made (.base 1) n0 0
private def n2 : Ix.Name := .made (.base 0) n1 0
private def n3 : Ix.Name := .made n2 (.base 4) 0

/-- Compiled left-hand pattern, free result 0 and variable ports 1 onwards. -/
def source : Graph := compilePattern Rule.i.lhs Rule.i.arity

private def g1 : Graph :=
  ⟨[((.base 0), .app), ((.base 1), .app), ((.base 4), .leaf), ((.base 5), .leaf), (n0, .stem)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.auxiliary (.base 1) 1), (.principal (.base 0))),
    ((.auxiliary (.base 1) 0), (.principal (.base 5))),
    ((.auxiliary (.base 0) 0), (.free 1)),
    ((.principal (.base 4)), (.auxiliary n0 0)),
    ((.principal (.base 1)), (.principal n0))], 2, 0⟩

private def g2 : Graph :=
  ⟨[((.base 0), .app), ((.base 4), .leaf), ((.base 5), .leaf), (n1, .fork)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.auxiliary (.base 0) 0), (.free 1)),
    ((.principal (.base 5)), (.auxiliary n1 1)),
    ((.principal (.base 0)), (.principal n1)),
    ((.principal (.base 4)), (.auxiliary n1 0))], 2, 0⟩

private def g3 : Graph :=
  ⟨[((.base 4), .leaf), ((.base 5), .leaf), (n2, .dispatch)],
   [((.free 1), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.principal (.base 4)), (.principal n2)),
    ((.principal (.base 5)), (.auxiliary n2 0))], 2, 0⟩

private def g4 : Graph :=
  ⟨[((.base 5), .leaf), (n3, .onLeaf)],
   [((.principal (.base 5)), (.principal n3)),
    ((.free 1), (.auxiliary n3 0)),
    ((.free 0), (.auxiliary n3 1))], 2, 0⟩

/-- Canonical event names assigned to the RHS compiler base indices. -/
def names : List Ix.Name := []

/-- Independently compiled RHS, with K/W resource agents. -/
def target : Graph := namedRhs Rule.i names

/-- The open source satisfies all W1 invariants. -/
theorem source_wf : Ix.WF source.net := source.wf (by decide)

private theorem event1 : AccountedStep source g1 appLeaf where
  event := ⟨(.base 2), (.base 3), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step1 : Ix.Step table source.net g1.net := event1.step

private theorem event2 : AccountedStep g1 g2 appStem where
  event := ⟨(.base 1), n0, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step2 : Ix.Step table g1.net g2.net := event2.step

private theorem event3 : AccountedStep g2 g3 appFork where
  event := ⟨(.base 0), n1, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step3 : Ix.Step table g2.net g3.net := event3.step

private theorem event4 : AccountedStep g3 g4 dispatchLeaf where
  event := ⟨n2, (.base 4), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step4 : Ix.Step table g3.net g4.net := event4.step

private theorem event5 : AccountedStep g4 target ruleI where
  event := ⟨n3, (.base 5), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step5 : Ix.Step table g4.net target.net := event5.step

/-- The same run, retaining its actual firing labels and resource balances. -/
theorem accounted : AccountedRun source [appLeaf, appStem, appFork, dispatchLeaf, ruleI] target :=
  .step event1 (.step event2 (.step event3 (.step event4 (.step event5 (.refl _)))))

/-- Exact local simulation, retaining all free variable ports. -/
theorem run : Ix.Steps table source.net 5 target.net :=
  .step step1 (.step step2 (.step step3 (.step step4 (.step step5 (.refl _)))))

/-- Free ports block further interactions, including the K/W resources. -/
theorem normal : Ix.Normal table target.net := graph_normal target (by decide)

/-- Agent ledger for this run: input plus creations equals output plus removals. -/
theorem ledger : source.cells.length + 4 = target.cells.length + 2 * 5 := by decide

end TreeCalculus.Ltc.Interaction.LocalI
