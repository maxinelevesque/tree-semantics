/-
# Eager interaction-net adequacy

**`Adequate.adequate`** and **`Adequate.term_adequate`** recover strict
application and closed-term evaluation from finishing eager nets. Finishing,
strong normalization, and existence of a strict value coincide; divergence
gives an infinite run. The context-general partial simulation discharges
**`Adequate.TreeFuelProgress`** and **`Adequate.TermFuelProgress`**, including
prefixes stopped inside all three S recursive calls. The finite triage
fragment and the earlier conditional interfaces remain available.

Not proved here. Lazy adequacy, standardization, and exact interaction costs
are separate. The divergence statements use absence of a strict value and
classical successor selection, rather than a fairness condition on schedules.
-/
import TreeCalculus.IxTreeAdequateGeneral
import TreeCalculus.IxTreeAdequateFragment
