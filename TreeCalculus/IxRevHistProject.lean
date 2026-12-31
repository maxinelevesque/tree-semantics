/-
# Eager projection of a freely framed history interaction

**`framedResult_operational_wire`** identifies every ordinary RHS wire of
an archive interaction with the corresponding actual eager firing, after
shifting the created cells past the residual. **`framedResult_live_kind`**
identifies their kind stores; **`framedResult_loops`** identifies their scalar
loops. `canonicalFrame_over` supplies matching free cables for every rule.
These are local operational projection results, including erasure and copy.

Not proved here. These sources consist of one pair with free cables. No
simulation of a history run in an arbitrary context, no compiled history
program, and no finishing-run input recovery are proved. The missing global
projection must handle ordinary boundary-to-boundary paths and maintain
separation of the operational and archive rails through arbitrary firings.
-/
import TreeCalculus.IxRevHistLocal

namespace TreeCalculus.Ix.Rev.Hist

/-- Two local framings agree on every ordinary cable. Archive frees are extra. -/
def FramingOver (t : Tag) (p : FinitePerm (boundarySize t.rule))
    (q : FinitePerm (boundarySize t.eager)) : Prop :=
  ∀ i ∈ List.range (boundarySize t.eager),
    p.forward (t.ordinaryBoundary i) = q.forward i

/-- The supplied paired frame extends the identity eager framing. -/
theorem canonicalFrame_over (t : Tag) :
    FramingOver t (canonicalFrame t) (FinitePerm.refl _) := by
  unfold FramingOver
  cases t <;> decide

/-- Ignore the reserved record index when relating actual created cells. -/
def shiftCreation : Name → Name
  | .made (.base 0) (.base 1) k => .made (.base 0) (.base 1) (k + 1)
  | n => n

/-- The matching eager firing on the ordinary free cables. -/
def eagerResult (t : Tag) (q : FinitePerm (boundarySize t.eager)) : Net TC.treeSig :=
  fire (openPair t.eager q) t.eager (.base 0) (.base 1)

theorem Tag.eager_mem (t : Tag) : t.eager ∈ TC.eagerTable := by cases t <;> decide

/-- Created live cells have exactly their eager kinds; only their indices shift. -/
theorem framedResult_live_kind (t : Tag) (p : FinitePerm (boundarySize t.rule))
    (q : FinitePerm (boundarySize t.eager)) (k : Nat) :
    (framedResult t p).agents (.made (.base 0) (.base 1) (k + 1)) =
      ((eagerResult t q).agents (.made (.base 0) (.base 1) k)).map Kind.live := by
  rw [show (framedResult t p).agents (.made (.base 0) (.base 1) (k + 1)) =
      t.rule.rhs.kinds[k + 1]? from fire_agents_created _ _ _ _ _,
    show (eagerResult t q).agents (.made (.base 0) (.base 1) k) =
      t.eager.rhs.kinds[k]? from fire_agents_created _ _ _ _ _]
  have hk : t.rule.rhs.kinds = Kind.record t :: t.eager.rhs.kinds.map Kind.live := rfl
  rw [hk, List.getElem?_cons_succ, List.getElem?_map]

/-- The operational copy of every valid eager body port remains valid. -/
theorem Tag.operational_port (t : Tag) :
    ∀ u ∈ t.eager.ports, t.operational u ∈ t.rule.ports := by
  cases t <;> decide

/-- The archive extension does not alter any wire of the eager rule body. -/
theorem Tag.operational_wire (t : Tag) :
    ∀ u ∈ t.eager.ports, wireOf t.rule.rhs.links (t.operational u) =
      (wireOf t.eager.rhs.links u).map t.operational := by
  cases t <;> decide

/-- Matching ordinary free cables commute with the created-cell shift. -/
theorem operational_livePort {t : Tag}
    {p : FinitePerm (boundarySize t.rule)} {q : FinitePerm (boundarySize t.eager)}
    (hf : FramingOver t p q) {u : RPort} (hu : u ∈ t.eager.ports) :
    livePort p (t.operational u) = mapPort shiftCreation (livePort q u) := by
  cases u with
  | cell k j => cases j <;> rfl
  | boundary i =>
    have hi := (t.eager.boundary_mem_ports i).mp hu
    exact congrArg Port.free (hf i (List.mem_range.mpr hi))

/-- **Every ordinary wire in a local history reduct projects to the wire
of the corresponding actual eager reduct.** -/
theorem framedResult_operational_wire {t : Tag}
    {p : FinitePerm (boundarySize t.rule)} {q : FinitePerm (boundarySize t.eager)}
    (hf : FramingOver t p q) {u : RPort} (hu : u ∈ t.eager.ports) :
    (framedResult t p).wire (mapPort shiftCreation (livePort q u)) =
      ((eagerResult t q).wire (livePort q u)).map (mapPort shiftCreation) := by
  have htw := historyTable_wellFormed t.rule t.mem_table
  have hew := TC.eagerTable_wellFormed t.eager t.eager_mem
  rw [← operational_livePort hf hu]
  change (fire (openPair t.rule p) t.rule (.base 0) (.base 1)).wire _ = _
  rw [openPair_fire_wire t.rule p htw (t.operational_port u hu), t.operational_wire u hu]
  rw [show (eagerResult t q).wire (livePort q u) =
    (wireOf t.eager.rhs.links u).map (livePort q) from openPair_fire_wire t.eager q hew hu]
  cases hw : wireOf t.eager.rhs.links u with
  | none => rfl
  | some v =>
    have hv : v ∈ t.eager.ports :=
      (hew.wiring.2 v).mp (by rw [hew.wiring.1.reverse hw]; rfl)
    exact congrArg some (operational_livePort hf hv)

/-- Local archive and eager surgery have the same scalar-loop count. -/
theorem framedResult_loops (t : Tag) (p : FinitePerm (boundarySize t.rule))
    (q : FinitePerm (boundarySize t.eager)) :
    (framedResult t p).loops = (eagerResult t q).loops := by
  rw [show (framedResult t p).loops = t.rule.rhs.loops from
    openPair_fire_loops t.rule p (historyTable_wellFormed _ t.mem_table),
    show (eagerResult t q).loops = t.eager.rhs.loops from
    openPair_fire_loops t.eager q (TC.eagerTable_wellFormed _ t.eager_mem)]
  rfl

end TreeCalculus.Ix.Rev.Hist
