/-
# Signature-independent internal wires and loop-free firing

**`cell_to_cell`** and **`no_loops_external`** generalize the eager surgery
interfaces to any signature. They reuse the established wire-composition
results, including counted scalar loops. These lemmas support the nested
suspension simulations without changing the frozen eager or lazy modules.

Not proved here. External auxiliary partners are sufficient for loop-free
surgery, not necessary. No normalization or sharing conclusion follows alone.
-/
import TreeCalculus.IxLazyRegion
import TreeCalculus.IxTreeBoundary

namespace TreeCalculus.Ix.Lazy

/-- Internal RHS links survive all interface eliminations. -/
theorem cell_to_cell {S : Signature} {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome)
    {k j l i : Nat}
    (he : wireOf r.rhs.links (.cell k j) = some (.cell l i)) :
    (fire N r a b).wire (Port.cell (.made a b k) j) =
      some (Port.cell (.made a b l) i) := by
  have away (c : Nat) (s : Nat) :
      ¬ ((Port.cell (.made a b c) s).owner = some a ∨
        (Port.cell (.made a b c) s).owner = some b) := by
    simp only [TC.cell_owner, Option.some.injEq, not_or]
    exact ⟨Ne.symm (Name.ne_made_left a b c), Ne.symm (Name.ne_made_right a b c)⟩
  have hi : initialWire N r a b (.port (Port.cell (.made a b k) j)) =
      some (.port (Port.cell (.made a b l) i)) := by
    have decode : createdPort a b (Port.cell (.made a b k) j) = some (.cell k j) := by
      cases j <;> simp [Port.cell, createdPort, createdIndex]
    simp [initialWire, decode, he, Rule.embed]
  have hc := Wire.compose_preserves (initialWire_valid hw hr ha) hi (r.joins a b)
    (fun e hm => by
      have hn := r.port_not_join a b _ (away k j)
      have hh := TC.wireEnds_entry hm
      exact ⟨fun eq => hn (eq ▸ hh.1), fun eq => hn (eq ▸ hh.2)⟩)
    (fun e hm => by
      have hn := r.port_not_join a b _ (away l i)
      have hh := TC.wireEnds_entry hm
      exact ⟨fun eq => hn (eq ▸ hh.1), fun eq => hn (eq ▸ hh.2)⟩)
  simp [fire, away k j, hc]

/-- No restriction on RHS boundary-to-boundary links is needed when all old
auxiliary partners survive outside the interacting pair. -/
theorem no_loops_external {S : Signature} {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    (hz : r.rhs.loops = 0)
    (hold : ∀ i, i < S.arity r.left + S.arity r.right →
      ∃ q, N.wire (r.oldAux a b i) = some q ∧
        ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).loops = N.loops := by
  have noLoops : (Wire.compose (initialWire N r a b) (r.joins a b)).2 = 0 := by
    apply TC.compose_no_loops_left (initialWire_valid hw hr hen.active.left) _
      (r.joins_linear (hen.active.ne hw.wiring))
      (initialWire_join_covered hw hr hen.left hen.right)
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, hq, ho⟩ := hold i (List.mem_range.mp hi)
    refine ⟨.port q, ?_, r.port_not_join a b q ho⟩
    have decode := hw.createdPort_none (b := b) hen.active.left (by rw [hq]; rfl)
    simp [initialWire, decode, hq]
  simp [fire, hz, noLoops]

/-- Every future creation is absent from the owner of a covered old port. -/
theorem owner_not_allocated {S : Signature} {N : Net S} (hw : WF N)
    {a b : Name} (ha : (N.agents a).isSome) {p : Port}
    (hp : (N.wire p).isSome) (k : Nat) : p.owner ≠ some (.made a b k) :=
  owner_ne_absent hw hp (hw.fresh ha k)

/-- A region at a consumer has an external attachment whenever its names
are distinct and the consumer has a sink principal. -/
theorem RegionShape.at_sink {N : Net lazySig} {q : Port} {t : Syntax}
    {ns : List Name} (h : RegionShape N q t ns) (hn : ns.Nodup)
    {c : Name} {k : lazySig.Kind} (hk : N.agents c = some k)
    (hs : lazyPolarity.principal k = false) (hq : q.owner = some c) :
    Region N q t ns := by
  refine ⟨h, hn, ?_⟩
  intro a ha he
  exact h.consumer_not_mem hk hs ((Option.some.inj (he.symm.trans hq)).symm ▸ ha)

end TreeCalculus.Ix.Lazy
