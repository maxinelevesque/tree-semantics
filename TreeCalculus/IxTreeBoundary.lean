/-
# Loop-free surgery with external old boundaries

**`compose_no_loops_left`** requires only the first endpoint of each join
to have a partner outside the whole eliminated interface.
**`fire_no_loops_external`** consequently covers boundary-to-boundary rules
as well as constructor-building rules, when all old auxiliaries face surviving
ports and the RHS has no explicit scalar loops.

Not proved here. This is a sufficient local condition, not a global loop
invariant. Application and selection simulations are separate constructions.
-/
import TreeCalculus.IxTreeSurgery

namespace TreeCalculus.Ix.TC

/-- External partners on one side of every join preclude closed components. -/
theorem compose_no_loops_left {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) (es : List (P × P)) (hd : (wireEnds es).Nodup)
    (hc : ∀ z ∈ wireEnds es, (w z).isSome)
    (hl : ∀ e ∈ es, ∃ p, w e.1 = some p ∧ p ∉ wireEnds es) :
    (Wire.compose w es).2 = 0 := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    have nd : x ≠ y ∧ x ∉ wireEnds es ∧ y ∉ wireEnds es ∧ (wireEnds es).Nodup := by
      simpa only [wireEnds, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hd
    obtain ⟨p, hx, hp⟩ := hl (x, y) (by simp)
    have hy := hc y (by simp [wireEnds])
    have hpy : p ≠ y := fun he => hp (by simp [wireEnds, he])
    have first : (Wire.glue w x y).2 = 0 := by
      cases he : w y with
      | none => simp [he] at hy
      | some q => simp [Wire.glue, nd.1, hx, he, hpy]
    have restCovered : ∀ z ∈ wireEnds es, ((Wire.glue w x y).1 z).isSome := by
      intro z hz
      exact (Wire.glue_support hw nd.1 (by rw [hx]; rfl) hy z).mpr
        ⟨hc z (by simp [wireEnds, hz]),
          fun he => nd.2.1 (he ▸ hz), fun he => nd.2.2.1 (he ▸ hz)⟩
    have restLeft : ∀ e ∈ es, ∃ p, (Wire.glue w x y).1 e.1 = some p ∧
        p ∉ wireEnds es := by
      intro e he
      obtain ⟨q, hq, hqn⟩ := hl e (by simp [he])
      have hm := (wireEnds_entry he).1
      refine ⟨q, Wire.glue_preserves hw hq
        (fun he => nd.2.1 (he ▸ hm)) (fun he => nd.2.2.1 (he ▸ hm))
        (fun he => hqn (by simp [wireEnds, he]))
        (fun he => hqn (by simp [wireEnds, he])), ?_⟩
      intro hm
      exact hqn (by simp [wireEnds, hm])
    have last := ih (Wire.glue_valid hw x y) nd.2.2.2 restCovered restLeft
    change (Wire.glue w x y).2 + (Wire.compose (Wire.glue w x y).1 es).2 = 0
    rw [first, last]

/-- No restriction on RHS boundary-to-boundary links is needed when all old
auxiliary partners survive outside the interacting pair. -/
theorem fire_no_loops_external {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    (hz : r.rhs.loops = 0)
    (hold : ∀ i, i < treeSig.arity r.left + treeSig.arity r.right →
      ∃ q, N.wire (r.oldAux a b i) = some q ∧
        ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).loops = N.loops := by
  have noLoops : (Wire.compose (initialWire N r a b) (r.joins a b)).2 = 0 := by
    apply compose_no_loops_left (initialWire_valid hw hr hen.active.left) _
      (r.joins_linear (hen.active.ne hw.wiring))
      (initialWire_join_covered hw hr hen.left hen.right)
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, hq, ho⟩ := hold i (List.mem_range.mp hi)
    refine ⟨.port q, ?_, r.port_not_join a b q ho⟩
    have decode := hw.createdPort_none (b := b) hen.active.left (by rw [hq]; rfl)
    simp [initialWire, decode, hq]
  simp [fire, hz, noLoops]

end TreeCalculus.Ix.TC
