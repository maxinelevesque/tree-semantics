/-
# Exact open local simulation: TF

**`run`** gives an exact-length W1 run from the compiled left-hand pattern
to the independently compiled resource-aware right-hand pattern, with its
explicit creation-name supply. **`normal`** says that the result has no active
principal pair. Every intermediate step is checked as a complete named graph,
including all wiring, coverage, ancestry and loop data.

The source TF rule is LTC V5 [disp], `disp-ic.md` §3.1, disp commit
`26e2509` (Python prototypes only). The interaction table is our own design.

Not proved here. Substitution of arbitrary regions for the free ports and
strict evaluation soundness are not established by this open local run.
-/
import TreeCalculus.LtcNetAccount

namespace TreeCalculus.Ltc.Interaction.LocalTf

private def n0 : Ix.Name := .made (.base 2) (.base 3) 0
private def n1 : Ix.Name := .made (.base 1) n0 0
private def n2 : Ix.Name := .made (.base 0) n1 0
private def n3 : Ix.Name := .made (.base 5) (.base 6) 0
private def n4 : Ix.Name := .made (.base 4) n3 0
private def n5 : Ix.Name := .made (.base 8) (.base 9) 0
private def n6 : Ix.Name := .made (.base 7) n5 0
private def n7 : Ix.Name := .made n2 n4 0
private def n8 : Ix.Name := .made n7 n6 0
private def n9 : Ix.Name := .made n7 n6 1
private def n10 : Ix.Name := .made n7 n6 2
private def n11 : Ix.Name := .made n7 n6 3

/-- Compiled left-hand pattern, free result 0 and variable ports 1 onwards. -/
def source : Graph := compilePattern Rule.tf.lhs Rule.tf.arity

private def g1 : Graph :=
  ⟨[((.base 0), .app), ((.base 1), .app), ((.base 4), .app), ((.base 5), .app), ((.base 6), .leaf), ((.base 7), .app), ((.base 8), .app), ((.base 9), .leaf), (n0, .stem)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.auxiliary (.base 1) 1), (.principal (.base 0))),
    ((.auxiliary (.base 5) 1), (.principal (.base 4))),
    ((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.auxiliary (.base 4) 0), (.free 2)),
    ((.auxiliary (.base 1) 0), (.free 3)),
    ((.auxiliary (.base 7) 1), (.auxiliary (.base 0) 0)),
    ((.auxiliary (.base 8) 1), (.principal (.base 7))),
    ((.principal (.base 8)), (.principal (.base 9))),
    ((.auxiliary (.base 8) 0), (.free 4)),
    ((.auxiliary (.base 7) 0), (.free 5)),
    ((.auxiliary (.base 4) 1), (.auxiliary n0 0)),
    ((.principal (.base 1)), (.principal n0))], 6, 0⟩

private def g2 : Graph :=
  ⟨[((.base 0), .app), ((.base 4), .app), ((.base 5), .app), ((.base 6), .leaf), ((.base 7), .app), ((.base 8), .app), ((.base 9), .leaf), (n1, .fork)],
   [((.auxiliary (.base 0) 1), (.free 0)),
    ((.auxiliary (.base 5) 1), (.principal (.base 4))),
    ((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.auxiliary (.base 4) 0), (.free 2)),
    ((.auxiliary (.base 7) 1), (.auxiliary (.base 0) 0)),
    ((.auxiliary (.base 8) 1), (.principal (.base 7))),
    ((.principal (.base 8)), (.principal (.base 9))),
    ((.auxiliary (.base 8) 0), (.free 4)),
    ((.auxiliary (.base 7) 0), (.free 5)),
    ((.free 3), (.auxiliary n1 1)),
    ((.principal (.base 0)), (.principal n1)),
    ((.auxiliary (.base 4) 1), (.auxiliary n1 0))], 6, 0⟩

private def g3 : Graph :=
  ⟨[((.base 4), .app), ((.base 5), .app), ((.base 6), .leaf), ((.base 7), .app), ((.base 8), .app), ((.base 9), .leaf), (n2, .dispatch)],
   [((.auxiliary (.base 5) 1), (.principal (.base 4))),
    ((.principal (.base 5)), (.principal (.base 6))),
    ((.auxiliary (.base 5) 0), (.free 1)),
    ((.auxiliary (.base 4) 0), (.free 2)),
    ((.auxiliary (.base 8) 1), (.principal (.base 7))),
    ((.principal (.base 8)), (.principal (.base 9))),
    ((.auxiliary (.base 8) 0), (.free 4)),
    ((.auxiliary (.base 7) 0), (.free 5)),
    ((.auxiliary (.base 7) 1), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.auxiliary (.base 4) 1), (.principal n2)),
    ((.free 3), (.auxiliary n2 0))], 6, 0⟩

private def g4 : Graph :=
  ⟨[((.base 4), .app), ((.base 7), .app), ((.base 8), .app), ((.base 9), .leaf), (n2, .dispatch), (n3, .stem)],
   [((.auxiliary (.base 4) 0), (.free 2)),
    ((.auxiliary (.base 8) 1), (.principal (.base 7))),
    ((.principal (.base 8)), (.principal (.base 9))),
    ((.auxiliary (.base 8) 0), (.free 4)),
    ((.auxiliary (.base 7) 0), (.free 5)),
    ((.auxiliary (.base 7) 1), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.auxiliary (.base 4) 1), (.principal n2)),
    ((.free 3), (.auxiliary n2 0)),
    ((.free 1), (.auxiliary n3 0)),
    ((.principal (.base 4)), (.principal n3))], 6, 0⟩

private def g5 : Graph :=
  ⟨[((.base 7), .app), ((.base 8), .app), ((.base 9), .leaf), (n2, .dispatch), (n4, .fork)],
   [((.auxiliary (.base 8) 1), (.principal (.base 7))),
    ((.principal (.base 8)), (.principal (.base 9))),
    ((.auxiliary (.base 8) 0), (.free 4)),
    ((.auxiliary (.base 7) 0), (.free 5)),
    ((.auxiliary (.base 7) 1), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.free 3), (.auxiliary n2 0)),
    ((.free 2), (.auxiliary n4 1)),
    ((.principal n2), (.principal n4)),
    ((.free 1), (.auxiliary n4 0))], 6, 0⟩

private def g6 : Graph :=
  ⟨[((.base 7), .app), (n2, .dispatch), (n4, .fork), (n5, .stem)],
   [((.auxiliary (.base 7) 0), (.free 5)),
    ((.auxiliary (.base 7) 1), (.auxiliary n2 1)),
    ((.free 0), (.auxiliary n2 2)),
    ((.free 3), (.auxiliary n2 0)),
    ((.free 2), (.auxiliary n4 1)),
    ((.principal n2), (.principal n4)),
    ((.free 1), (.auxiliary n4 0)),
    ((.free 4), (.auxiliary n5 0)),
    ((.principal (.base 7)), (.principal n5))], 6, 0⟩

private def g7 : Graph :=
  ⟨[(n2, .dispatch), (n4, .fork), (n6, .fork)],
   [((.free 0), (.auxiliary n2 2)),
    ((.free 3), (.auxiliary n2 0)),
    ((.free 2), (.auxiliary n4 1)),
    ((.principal n2), (.principal n4)),
    ((.free 1), (.auxiliary n4 0)),
    ((.free 5), (.auxiliary n6 1)),
    ((.auxiliary n2 1), (.principal n6)),
    ((.free 4), (.auxiliary n6 0))], 6, 0⟩

private def g8 : Graph :=
  ⟨[(n6, .fork), (n7, .onFork)],
   [((.free 5), (.auxiliary n6 1)),
    ((.free 4), (.auxiliary n6 0)),
    ((.free 3), (.auxiliary n7 2)),
    ((.principal n6), (.principal n7)),
    ((.free 0), (.auxiliary n7 3)),
    ((.free 1), (.auxiliary n7 0)),
    ((.free 2), (.auxiliary n7 1))], 6, 0⟩

/-- Canonical event names assigned to the RHS compiler base indices. -/
def names : List Ix.Name := [n11, n10, n9, n8]

/-- Independently compiled RHS, with K/W resource agents. -/
def target : Graph := namedRhs Rule.tf names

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

private theorem event5 : AccountedStep g4 g5 appStem where
  event := ⟨(.base 4), n3, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step5 : Ix.Step table g4.net g5.net := event5.step

private theorem event6 : AccountedStep g5 g6 appLeaf where
  event := ⟨(.base 8), (.base 9), by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step6 : Ix.Step table g5.net g6.net := event6.step

private theorem event7 : AccountedStep g6 g7 appStem where
  event := ⟨(.base 7), n5, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step7 : Ix.Step table g6.net g7.net := event7.step

private theorem event8 : AccountedStep g7 g8 dispatchFork where
  event := ⟨n2, n4, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step8 : Ix.Step table g7.net g8.net := event8.step

private theorem event9 : AccountedStep g8 target ruleTf where
  event := ⟨n7, n6, by decide⟩
  distinct := by decide
  agents := by decide
  nodes := by decide

private theorem step9 : Ix.Step table g8.net target.net := event9.step

/-- The same run, retaining its actual firing labels and resource balances. -/
theorem accounted : AccountedRun source [appLeaf, appStem, appFork, appLeaf, appStem, appLeaf, appStem, dispatchFork, ruleTf] target :=
  .step event1 (.step event2 (.step event3 (.step event4 (.step event5 (.step event6 (.step event7 (.step event8 (.step event9 (.refl _)))))))))

/-- Exact local simulation, retaining all free variable ports. -/
theorem run : Ix.Steps table source.net 9 target.net :=
  .step step1 (.step step2 (.step step3 (.step step4 (.step step5 (.step step6 (.step step7 (.step step8 (.step step9 (.refl _)))))))))

/-- Free ports block further interactions, including the K/W resources. -/
theorem normal : Ix.Normal table target.net := graph_normal target (by decide)

/-- Agent ledger for this run: input plus creations equals output plus removals. -/
theorem ledger : source.cells.length + 12 = target.cells.length + 2 * 9 := by decide

end TreeCalculus.Ltc.Interaction.LocalTf
