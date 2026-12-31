/-
# A wire through one eliminated boundary socket

**`compose_bridge`** follows a path through one join in any linear,
fully covered join list. Its two surviving endpoints are wired together.
**`fire_boundary_wire`** specializes it to a newly created port attached
to a rule boundary and an outside port attached to the old auxiliary.

Not proved here. Longer paths alternating through several boundary slots
are handled by the firing algorithm, but not classified by this lemma.
-/
import TreeCalculus.IxFiring
import TreeCalculus.IxWirePerm

namespace TreeCalculus.Ix.Rev

/-- A one-join path survives every other join, in any enumeration order. -/
theorem compose_bridge {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) (js : List (P × P)) (hd : (wireEnds js).Nodup)
    (hc : ∀ z ∈ wireEnds js, (w z).isSome) {x y p q : P}
    (hm : (x, y) ∈ js) (hy : w y = some p) (hx : w x = some q)
    (hp : p ∉ wireEnds js) (hq : q ∉ wireEnds js) :
    (Wire.compose w js).1 p = some q := by
  have he := Wire.compose_perm hw (List.perm_cons_erase hm) hd hc
  have hxy : x ≠ y := by
    have hend := wireEnds_perm (List.perm_cons_erase hm)
    have hn := hend.nodup hd
    simp only [wireEnds, List.nodup_cons, List.mem_cons, not_or] at hn
    exact hn.1.1
  have hxmem : x ∈ wireEnds js := by
    rw [(wireEnds_perm (List.perm_cons_erase hm)).mem_iff]
    simp [wireEnds]
  have hymem : y ∈ wireEnds js := by
    rw [(wireEnds_perm (List.perm_cons_erase hm)).mem_iff]
    simp [wireEnds]
  have hpx : p ≠ x := fun e => hp (e ▸ hxmem)
  have hpy : p ≠ y := fun e => hp (e ▸ hymem)
  have hqx : q ≠ x := fun e => hq (e ▸ hxmem)
  have hqy : q ≠ y := fun e => hq (e ▸ hymem)
  have edge : (Wire.glue w x y).1 p = some q := by
    simp [Wire.glue, hxy, hx, hy, hqy, hpx, hpy]
  have outside (z : P) (hz : z ∉ wireEnds js) :
      ∀ e ∈ js.erase (x, y), z ≠ e.1 ∧ z ≠ e.2 := by
    intro e hem
    have hejs := List.mem_of_mem_erase hem
    have ends : e.1 ∈ wireEnds js ∧ e.2 ∈ wireEnds js := by
      have hperm := wireEnds_perm (List.perm_cons_erase hejs)
      constructor <;> apply hperm.mem_iff.mpr <;> simp [wireEnds]
    exact ⟨fun e => hz (e ▸ ends.1), fun e => hz (e ▸ ends.2)⟩
  rw [he]
  exact Wire.compose_preserves (Wire.glue_valid hw x y) edge _ (outside p hp) (outside q hq)

/-- A new port facing a boundary is connected directly to the outside partner. -/
theorem fire_boundary_wire {S : Signature} {N : Net S} (hn : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) {k j i : Nat} {q : Port}
    (hi : i < S.arity r.left + S.arity r.right)
    (hbody : wireOf r.rhs.links (.boundary i) = some (.cell k j))
    (hold : N.wire (r.oldAux a b i) = some q)
    (hqo : q.owner ≠ some a ∧ q.owner ≠ some b) :
    (fire N r a b).wire (Port.cell (.made a b k) j) = some q := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  have hab := (ActivePair.mk hpa hpb hj).ne hn.wiring
  have outside : ∀ p : Port, p.owner ≠ some a ∧ p.owner ≠ some b →
      Socket.port p ∉ wireEnds (r.joins a b) := by
    intro p hp hm
    obtain ⟨z, hz, he | he⟩ := (r.mem_join_ends a b (.port p)).mp hm
    · have he' : p = r.oldAux a b z := Socket.port.inj he
      rw [he'] at hp
      unfold Rule.oldAux at hp
      split at hp
      · exact hp.1 rfl
      · exact hp.2 rfl
    · cases he
  have newown : (Port.cell (.made a b k) j).owner ≠ some a ∧
      (Port.cell (.made a b k) j).owner ≠ some b := by
    cases j <;> simp [Port.cell, Port.owner, Ne.symm (Name.ne_made_left a b k),
      Ne.symm (Name.ne_made_right a b k)]
  have olddecode : createdPort a b (r.oldAux a b i) = none := by
    unfold Rule.oldAux
    split <;> simp [createdPort, hn.createdIndex_none hpa hpa,
      hn.createdIndex_none hpa hpb]
  have hy : initialWire N r a b (.boundary i) =
      some (.port (Port.cell (.made a b k) j)) := by simp [initialWire, hbody, Rule.embed]
  have hx : initialWire N r a b (.port (r.oldAux a b i)) = some (.port q) := by
    simp [initialWire, olddecode, hold]
  have edge := compose_bridge (initialWire_valid hn hr hpa) (r.joins a b)
    (r.joins_linear hab) (initialWire_join_covered hn hr ha hb)
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) hy hx
    (outside _ newown) (outside _ hqo)
  simp only [fire]
  rw [ite_eq_right (not_or.mpr newown), edge]

end TreeCalculus.Ix.Rev
