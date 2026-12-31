/-
# Created-cell wiring and preservation of external ports

**`fire_cell_to_cell`** exposes a link entirely inside a rule body after the
actual socket surgery. The framing field `LocalChange.wires` and `LocalChange.external_owner`
transport old context connections and ownership exclusions through a local
replacement. `treeSize_eq_size` relates the region count to `Tree.size`.

Not proved here. These pointwise equations do not construct a complete copy,
erase, or application simulation, and do not handle boundary-to-boundary links.
-/
import TreeCalculus.IxTreeCompose

namespace TreeCalculus.Ix.TC

/-- Internal RHS links survive all interface eliminations. -/
theorem fire_cell_to_cell {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome)
    {k j l i : Nat}
    (he : wireOf r.rhs.links (.cell k j) = some (.cell l i)) :
    (fire N r a b).wire (Port.cell (.made a b k) j) =
      some (Port.cell (.made a b l) i) := by
  have away (c : Nat) (s : Nat) :
      ¬ ((Port.cell (.made a b c) s).owner = some a ∨
        (Port.cell (.made a b c) s).owner = some b) := by
    simp only [cell_owner, Option.some.injEq, not_or]
    exact ⟨Ne.symm (Name.ne_made_left a b c), Ne.symm (Name.ne_made_right a b c)⟩
  have hi : initialWire N r a b (.port (Port.cell (.made a b k) j)) =
      some (.port (Port.cell (.made a b l) i)) := by
    have decode : createdPort a b (Port.cell (.made a b k) j) = some (.cell k j) := by
      cases j <;> simp [Port.cell, createdPort, createdIndex]
    simp [initialWire, decode, he, Rule.embed]
  have hc := Wire.compose_preserves (initialWire_valid hw hr ha) hi (r.joins a b)
    (fun e hm => by
      have hn := r.port_not_join a b _ (away k j)
      have hh := wireEnds_entry hm
      exact ⟨fun eq => hn (eq ▸ hh.1), fun eq => hn (eq ▸ hh.2)⟩)
    (fun e hm => by
      have hn := r.port_not_join a b _ (away l i)
      have hh := wireEnds_entry hm
      exact ⟨fun eq => hn (eq ▸ hh.1), fun eq => hn (eq ▸ hh.2)⟩)
  simp [fire, away k j, hc]

/-- An external old wired port cannot be owned by any result-support agent. -/
theorem LocalChange.external_owner {N G : Net treeSig} {bs as : List Name}
    (h : LocalChange N G bs as) (hw : WF N) {q : Port}
    (hq : (N.wire q).isSome) (ho : ∀ c ∈ bs, q.owner ≠ some c) :
    ∀ c ∈ as, q.owner ≠ some c := by
  intro c hc
  by_cases hb : c ∈ bs
  · exact ho c hb
  · exact owner_ne_of_absent hw hq (h.fresh c hc hb)

/-- Region size is exactly the existing tree node count. -/
theorem treeSize_eq_size (t : Tree) : treeSize t = t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp [treeSize, Tree.size, ih]
  | fork t u iht ihu => simp [treeSize, Tree.size, iht, ihu]

end TreeCalculus.Ix.TC
