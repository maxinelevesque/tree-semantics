/-
# Exact open local simulation: K

**`run`** gives an exact-length W1 run from the compiled left-hand pattern
to the independently compiled resource-aware right-hand pattern, with its
explicit creation-name supply. **`normal`** says that the result has no active
principal pair. Every intermediate step is checked as a complete named graph,
including all wiring, coverage, ancestry and loop data.

The source K rule is LTC V5 [disp], `disp-ic.md` §3.1, disp commit
`26e2509` (Python prototypes only). The interaction table is our own design.

Not proved here. Substitution of arbitrary regions for the free ports and
strict evaluation soundness are not established by this open local run.
-/
import TreeCalculus.LtcNetAccount

namespace TreeCalculus.Ltc.Interaction.LocalK

private def n0 : Ix.Name := .made (.base 2) (.base 3) 0
private def n1 : Ix.Name := .made (.base 1) n0 0
private def n2 : Ix.Name := .made (.base 0) n1 0
private def n3 : Ix.Name := .made (.base 5) (.base 6) 0
private def n4 : Ix.Name := .made n2 (.base 4) 0
private def n5 : Ix.Name := .made n4 n3 0

/-- Compiled left-hand pattern, free result 0 and variable ports 1 onwards. -/
def source : Graph := compilePattern Rule.k.lhs Rule.k.arity

private def g1 : Graph :=
  ⟨[((.base 0), .app), ((.base 1), .app), ((.base 4), .leaf), ((.base 5), .app), ((.base 6), .leaf), (n0, .stem)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.auxiliary (.base 1) 1), (.principal (.base 0))),
    ((.auxiliary (.base 5) 1), (.auxiliary (.base 1) 0)),
    ((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.auxiliary (.base 0) 0), (.free 2)),
    ((.principal (.base 4)), (.auxiliary n0 0)),
    ((.principal (.base 1)), (.principal n0))], 3, 0⟩

private def g2 : Graph :=
  ⟨[((.base 0), .app), ((.base 4), .leaf), ((.base 5), .app), ((.base 6), .leaf), (n1, .fork)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.auxiliary (.base 0) 0), (.free 2)),
    ((.auxiliary (.base 5) 1), (.auxiliary n1 1)),
    ((.principal (.base 0)), (.principal n1)),
    ((.principal (.base 4)), (.auxiliary n1 0))], 3, 0⟩

private def g3 : Graph :=
  ⟨[((.base 4), .leaf), ((.base 5), .app), ((.base 6), .leaf), (n2, .dispatch)],
   [((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.free 2), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.principal (.base 4)), (.principal n2)),
    ((.auxiliary (.base 5) 1), (.auxiliary n2 0))], 3, 0⟩

private def g4 : Graph :=
  ⟨[((.base 4), .leaf), (n2, .dispatch), (n3, .stem)],
   [((.free 2), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.principal (.base 4)), (.principal n2)),
    ((.free 1), (.auxiliary n3 0)),
    ((.auxiliary n2 0), (.principal n3))], 3, 0⟩

private def g5 : Graph :=
  ⟨[(n3, .stem), (n4, .onLeaf)],
   [((.free 1), (.auxiliary n3 0)),
    ((.principal n3), (.principal n4)),
    ((.free 2), (.auxiliary n4 0)),
    ((.free 0), (.auxiliary n4 1))], 3, 0⟩

/-- Canonical event names assigned to the RHS compiler base indices. -/
def names : List Ix.Name := [n5]

/-- Independently compiled RHS, with K/W resource agents. -/
def target : Graph := namedRhs Rule.k names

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

private theorem event4 : AccountedStep g3 g4 appLeaf where
  event := ⟨(.base 5), (.base 6), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step4 : Ix.Step table g3.net g4.net := event4.step

private theorem event5 : AccountedStep g4 g5 dispatchLeaf where
  event := ⟨n2, (.base 4), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step5 : Ix.Step table g4.net g5.net := event5.step

private theorem event6 : AccountedStep g5 target ruleK where
  event := ⟨n4, n3, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step6 : Ix.Step table g5.net target.net := event6.step

/-- The same run, retaining its actual firing labels and resource balances. -/
theorem accounted : AccountedRun source [appLeaf, appStem, appFork, appLeaf, dispatchLeaf, ruleK] target :=
  .step event1 (.step event2 (.step event3 (.step event4 (.step event5 (.step event6 (.refl _))))))

/-- Exact local simulation, retaining all free variable ports. -/
theorem run : Ix.Steps table source.net 6 target.net :=
  .step step1 (.step step2 (.step step3 (.step step4 (.step step5 (.step step6 (.refl _))))))

/-- Free ports block further interactions, including the K/W resources. -/
theorem normal : Ix.Normal table target.net := graph_normal target (by decide)

/-- Agent ledger for this run: input plus creations equals output plus removals. -/
theorem ledger : source.cells.length + 6 = target.cells.length + 2 * 6 := by decide

end TreeCalculus.Ltc.Interaction.LocalK
