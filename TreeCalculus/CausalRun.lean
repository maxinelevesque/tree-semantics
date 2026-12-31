/-
# A finishing interaction-net computation as finite causal time

**`finiteOrder`** restricts to F3's intrinsic occurring-event subtype before
supplying the exhaustive enumeration required by processor scheduling.
**`work_agrees`** and **`span_agrees`** identify its costs with F3's costs.
**`work_eq_steps`** gives the exact interaction count of every finishing run;
`work_independent` and `span_independent` remove the reference-run choice.

Not proved here. Executing causal layers requires the enabling
characterization left open in F3. Processor bounds, conditional execution,
and the concrete example are in the other CausalRun files. No guarded (Löb)
property of net runs is proved: over a finite causal order it would reduce to
well-founded induction (for example `Causal.depth_least`); realizability over
causal time is W3's `CausalTripos`.
-/
import TreeCalculus.CausalShift
import TreeCalculus.CausalSched
import TreeCalculus.CausalSchedSerial
import TreeCalculus.CausalSchedExist
import TreeCalculus.IxEventSpan

namespace TreeCalculus.Causal.Run

variable {S : Ix.Signature} {T : Ix.Table S} {N : Ix.Net S}

/-- Finite causal time on occurring events, never on all possible labels. -/
noncomputable def finiteOrder (c : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N) :
    Sched.FiniteOrder c.time where
  events := c.enumerate ht hd hw
  nodup := c.enumerate_nodup ht hd hw
  complete := c.mem_enumerate ht hd hw
  past := c.finitePast ht hd hw

/-- Unit-event work is exactly F3's intrinsic cardinality. -/
theorem work_agrees (c : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N) :
    (finiteOrder c ht hd hw).work = c.work ht hd hw := rfl

/-- The finite-order height is exactly F3's causal span. -/
theorem span_agrees (c : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N) :
    (finiteOrder c ht hd hw).span = c.span ht hd hw := rfl

/-- Work agrees with every finishing W1 run's exact interaction count. -/
theorem work_eq_steps (c : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N)
    {G : Ix.Net S} {n : Nat} (g : Ix.Steps T N n G) (hg : Ix.Normal T G) :
    (finiteOrder c ht hd hw).work = n := c.work_eq_steps ht hd hw g hg

/-- Finite-order work does not depend on the reference finishing run. -/
theorem work_independent (c d : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N) :
    (finiteOrder c ht hd hw).work = (finiteOrder d ht hd hw).work :=
  c.work_independent d ht hd hw

/-- Finite-order span does not depend on the reference finishing run. -/
theorem span_independent (c d : Ix.Event.Finishing T N)
    (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N) :
    (finiteOrder c ht hd hw).span = (finiteOrder d ht hd hw).span :=
  c.span_independent d ht hd hw

end TreeCalculus.Causal.Run
