/-
# A sufficient condition for loop-free local surgery

**`compose_no_loops`** proves that interface elimination adds no scalar loops
when every interface socket initially faces an external partner.
**`fire_no_loops`** specializes this to rules whose boundaries face created
cells and whose old auxiliaries face surviving ports. This covers the local
constructor-building, copy, and erase propagation rules, once their context
side conditions are supplied.

Not proved here. This sufficient condition does not cover boundary-to-boundary
rules such as K. No general zero-loop invariant or simulation is asserted.
-/
import TreeCalculus.IxTreeReconnect

namespace TreeCalculus.Ix.TC

/-- An interface whose sockets all face outside the interface closes no loops. -/
theorem compose_no_loops {P : Type} [DecidableEq P] {w : Wire P} (hw : Wire.Valid w)
    (es : List (P × P)) (hd : (wireEnds es).Nodup)
    (hex : ∀ z ∈ wireEnds es, ∃ p, w z = some p ∧ p ∉ wireEnds es) :
    (Wire.compose w es).2 = 0 := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    have hd' : x ≠ y ∧ x ∉ wireEnds es ∧ y ∉ wireEnds es ∧ (wireEnds es).Nodup := by
      simpa only [wireEnds, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hd
    obtain ⟨p, hx, hp⟩ := hex x (by simp [wireEnds])
    obtain ⟨q, hy, _⟩ := hex y (by simp [wireEnds])
    have hpy : p ≠ y := fun he => hp (by simp [wireEnds, he])
    have first : (Wire.glue w x y).2 = 0 := by
      simp [Wire.glue, hd'.1, hx, hy, hpy]
    have rest : ∀ z ∈ wireEnds es,
        ∃ p, (Wire.glue w x y).1 z = some p ∧ p ∉ wireEnds es := by
      intro z hz
      obtain ⟨t, hzt, ht⟩ := hex z (by simp [wireEnds, hz])
      have hzx : z ≠ x := fun he => hd'.2.1 (he ▸ hz)
      have hzy : z ≠ y := fun he => hd'.2.2.1 (he ▸ hz)
      have htx : t ≠ x := fun he => ht (by simp [wireEnds, he])
      have hty : t ≠ y := fun he => ht (by simp [wireEnds, he])
      refine ⟨t, Wire.glue_preserves hw hzt hzx hzy htx hty, ?_⟩
      intro hmem
      exact ht (by simp [wireEnds, hmem])
    have last := ih (Wire.glue_valid hw x y) hd'.2.2.2 rest
    change (Wire.glue w x y).2 +
      (Wire.compose (Wire.glue w x y).1 es).2 = 0
    rw [first, last]

/-- Boundary-to-cell rules create no loops when every old auxiliary is attached
to a surviving port. There is no adjacency assumption elsewhere in the net. -/
theorem fire_no_loops {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    (hz : r.rhs.loops = 0)
    (hold : ∀ i, i < treeSig.arity r.left + treeSig.arity r.right →
      ∃ q, N.wire (r.oldAux a b i) = some q ∧
        ¬ (q.owner = some a ∨ q.owner = some b))
    (hnew : ∀ i, i < treeSig.arity r.left + treeSig.arity r.right →
      ∃ k j, wireOf r.rhs.links (.boundary i) = some (.cell k j)) :
    (fire N r a b).loops = N.loops := by
  have hpa := hen.active.left
  have hab := hen.active.ne hw.wiring
  have noLoops : (Wire.compose (initialWire N r a b) (r.joins a b)).2 = 0 := by
    apply compose_no_loops (initialWire_valid hw hr hpa) _ (r.joins_linear hab)
    intro z hz'
    obtain ⟨i, hi, he⟩ := (r.mem_join_ends a b z).mp hz'
    rcases he with rfl | rfl
    · obtain ⟨q, hq, hqa⟩ := hold i hi
      have hd := hw.createdPort_none (b := b) hpa (by rw [hq]; rfl)
      refine ⟨.port q, ?_, r.port_not_join a b q hqa⟩
      simp [initialWire, hd, hq]
    · obtain ⟨k, j, hcell⟩ := hnew i hi
      refine ⟨.port (Port.cell (.made a b k) j), ?_, r.port_not_join a b _ ?_⟩
      · simp [initialWire, hcell, Rule.embed]
      · simp only [cell_owner, Option.some.injEq, not_or]
        exact ⟨Ne.symm (Name.ne_made_left a b k), Ne.symm (Name.ne_made_right a b k)⟩
  simp [fire, hz, noLoops]

end TreeCalculus.Ix.TC
