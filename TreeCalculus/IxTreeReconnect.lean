/-
# Reconnecting a rule boundary to a created cell

**`compose_reconnect`** exposes a selected interface fusion inside a linear
finite composition: external partners of that join become directly wired.
**`fire_boundary_to_cell`** lifts this to actual interaction-net firing. If an
old auxiliary is wired to a surviving port and its RHS boundary is wired to a
created cell slot, the surviving port is wired to that slot after firing.
Arbitrary other auxiliary adjacency and loops are retained.

Not proved here. This is one local reconnection equation, not a complete
copy, erase, or application simulation. It makes no zero-loop assertion.
-/
import TreeCalculus.IxTreeReadback

namespace TreeCalculus.Ix.TC

theorem wireEnds_entry {P : Type} {es : List (P × P)} {e : P × P} (h : e ∈ es) :
    e.1 ∈ wireEnds es ∧ e.2 ∈ wireEnds es := by
  induction es with
  | nil => cases h
  | cons f fs ih =>
    rcases f with ⟨x, y⟩
    rcases List.mem_cons.mp h with he | ht
    · subst e
      simp [wireEnds]
    · obtain ⟨hl, hr⟩ := ih ht
      constructor <;> simp [wireEnds, hl, hr]

/-- Fusing any selected join reconnects its two external partners, independently
of all the other joins. The partners must lie outside the whole join interface. -/
theorem compose_reconnect {P : Type} [DecidableEq P] {w : Wire P} (hw : Wire.Valid w)
    {es : List (P × P)} (hd : (wireEnds es).Nodup)
    (hc : ∀ z ∈ wireEnds es, (w z).isSome) {x y p q : P}
    (hxy : (x, y) ∈ es) (hx : w x = some p) (hy : w y = some q)
    (hp : p ∉ wireEnds es) (hq : q ∉ wireEnds es) :
    (Wire.compose w es).1 p = some q := by
  obtain ⟨front, back, he⟩ := List.mem_iff_append.mp hxy
  have perm : es.Perm ((x, y) :: (front ++ back)) := by
    rw [he]
    exact List.perm_middle
  have hperm := wireEnds_perm perm
  have hd' : (wireEnds ((x, y) :: (front ++ back))).Nodup := hperm.nodup_iff.mp hd
  have hne : x ≠ y := by
    have hd'' := List.nodup_cons.mp hd'
    intro heq
    exact hd''.1 (by simp [heq])
  have hpx : p ≠ x := fun heq => hp (heq ▸ (wireEnds_entry hxy).1)
  have hpy : p ≠ y := fun heq => hp (heq ▸ (wireEnds_entry hxy).2)
  have preserve : ∀ z, z ∉ wireEnds es →
      ∀ e ∈ front ++ back, z ≠ e.1 ∧ z ≠ e.2 := by
    intro z hz e he'
    have hend := wireEnds_entry he'
    constructor
    · intro heq
      apply hz
      apply hperm.mem_iff.mpr
      simp only [wireEnds, List.mem_cons]
      exact Or.inr (Or.inr (heq ▸ hend.1))
    · intro heq
      apply hz
      apply hperm.mem_iff.mpr
      simp only [wireEnds, List.mem_cons]
      exact Or.inr (Or.inr (heq ▸ hend.2))
  rw [Wire.compose_perm hw perm hd hc]
  exact Wire.compose_preserves (Wire.glue_valid hw x y)
    (Wire.glue_reconnect hne hx hy hpy hpx) (front ++ back)
    (preserve p hp) (preserve q hq)

theorem cell_owner (a : Name) (j : Nat) : (Port.cell a j).owner = some a := by
  cases j <;> rfl

/-- One RHS boundary-to-cell link induces the corresponding actual old/new wire.
Both consumed agents and all other boundary joins remain unrestricted. -/
theorem fire_boundary_to_cell {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b) {i k j : Nat} {q : Port}
    (hi : i < treeSig.arity r.left + treeSig.arity r.right)
    (hold : N.wire (r.oldAux a b i) = some q)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.cell k j))
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).wire q = some (Port.cell (.made a b k) j) := by
  have hpa := hen.active.left
  have hab := hen.active.ne hw.wiring
  have oldDecode : createdPort a b (r.oldAux a b i) = none :=
    hw.createdPort_none hpa (by rw [hold]; rfl)
  have oldWire : initialWire N r a b (.port (r.oldAux a b i)) = some (.port q) := by
    simp [initialWire, oldDecode, hold]
  have newWire : initialWire N r a b (.boundary i) =
      some (.port (Port.cell (.made a b k) j)) := by
    simp [initialWire, hlink, Rule.embed]
  have newAway : ¬ ((Port.cell (.made a b k) j).owner = some a ∨
      (Port.cell (.made a b k) j).owner = some b) := by
    simp only [cell_owner, Option.some.injEq, not_or]
    exact ⟨Ne.symm (Name.ne_made_left a b k), Ne.symm (Name.ne_made_right a b k)⟩
  have hjoin : (.port (r.oldAux a b i), Socket.boundary i) ∈ r.joins a b := by
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  have he := compose_reconnect (initialWire_valid hw hr hpa) (r.joins_linear hab)
    (initialWire_join_covered hw hr hen.left hen.right) hjoin oldWire newWire
    (r.port_not_join a b q hq) (r.port_not_join a b _ newAway)
  simp [fire, hq, he]

end TreeCalculus.Ix.TC
