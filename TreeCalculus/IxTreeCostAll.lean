/-
# Exact eager costs, evaluator comparisons, and contextual cost equality

The `TreeCalculus.Ix.TC.Cost` modules prove exact interaction costs for all
seven strict evaluation rules, transport those costs through arbitrary local
circuits, and identify standalone and computation-input duplication counts.
They give a linear comparison with `EvalC`, a corrected comparison with
`EvalDisp`, and exact reversible-trace costs on the no-skipping fragment.
Counterexamples refute the uncorrected dispatch-only formula and unrestricted
identification of reversible trace volumes with strict counts.

Not proved here. A structural decomposition of the dispatch gap, and a
labelled-run identification of strict copy/erase quantities for every schedule,
remain open. Lazy costs and adequacy are outside this module chain.
-/
import TreeCalculus.IxTreeCostContext
import TreeCalculus.IxTreeCostTrace
import TreeCalculus.IxTreeCostLedger
