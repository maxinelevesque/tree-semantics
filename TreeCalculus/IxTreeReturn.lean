/-
# Returning a region across a boundary-to-boundary link

**`compose_reconnect_two`** follows a two-join path through a linear socket
interface. **`fire_boundary_to_boundary`** gives the resulting surviving
old-to-old wire for an actual firing. It covers direct returns such as K and
leaf triage without replacing the returned constructor region.

Not proved here. The path equation alone does not simulate K or triage;
those cases also erase discarded regions and account for their support.
-/
import TreeCalculus.IxTreeBoundary

namespace TreeCalculus.Ix.TC

/-- A path through two eliminated joins reconnects its external endpoints. -/
theorem compose_reconnect_two {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) {es : List (P × P)} (hd : (wireEnds es).Nodup)
    (hc : ∀ z ∈ wireEnds es, (w z).isSome) {x y z t p q : P}
    (hxy : (x, y) ∈ es) (hzt : (z, t) ∈ es) (hyz : y ≠ t)
    (hx : w x = some p) (hy : w y = some t) (hz : w z = some q)
    (hp : p ∉ wireEnds es) (hq : q ∉ wireEnds es) :
    (Wire.compose w es).1 p = some q := by
  have ene : (z, t) ≠ (x, y) := by
    intro he
    have ht : t = y := congrArg Prod.snd he
    exact hyz ht.symm
  have mem₂ : (z, t) ∈ es.erase (x, y) := (List.mem_erase_of_ne ene).mpr hzt
  have perm : es.Perm ((x, y) :: (z, t) :: (es.erase (x, y)).erase (z, t)) :=
    (List.perm_cons_erase hxy).trans ((List.perm_cons_erase mem₂).cons _)
  let rest := (es.erase (x, y)).erase (z, t)
  have nd : x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ x ∉ wireEnds rest ∧
      y ≠ z ∧ y ≠ t ∧ y ∉ wireEnds rest ∧ z ≠ t ∧
      z ∉ wireEnds rest ∧ t ∉ wireEnds rest ∧ (wireEnds rest).Nodup := by
    have hh := (wireEnds_perm perm).nodup_iff.mp hd
    simpa only [wireEnds, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hh
  have outNe (v : P) (hv : v ∉ wireEnds es) : v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ t := by
    exact ⟨fun he => hv (he ▸ (wireEnds_entry hxy).1),
      fun he => hv (he ▸ (wireEnds_entry hxy).2),
      fun he => hv (he ▸ (wireEnds_entry hzt).1),
      fun he => hv (he ▸ (wireEnds_entry hzt).2)⟩
  have pn := outNe p hp
  have qn := outNe q hq
  have first : (Wire.glue w x y).1 p = some t :=
    Wire.glue_reconnect nd.1 hx hy pn.2.1 pn.1
  have secondOld : (Wire.glue w x y).1 z = some q :=
    Wire.glue_preserves hw hz (Ne.symm nd.2.1) (Ne.symm nd.2.2.2.2.1) qn.1 qn.2.1
  have secondNew : (Wire.glue w x y).1 t = some p :=
    (Wire.glue_valid hw x y).reverse first
  have wire : (Wire.glue (Wire.glue w x y).1 z t).1 q = some p :=
    Wire.glue_reconnect nd.2.2.2.2.2.2.2.1 secondOld secondNew qn.2.2.2 qn.2.2.1
  have last : (Wire.compose (Wire.glue (Wire.glue w x y).1 z t).1 rest).1 p = some q := by
    apply Wire.compose_preserves (Wire.glue_valid (Wire.glue_valid hw x y) z t)
      ((Wire.glue_valid (Wire.glue_valid hw x y) z t).reverse wire)
    · intro e he
      have hm := wireEnds_entry he
      have hn : p ∉ wireEnds rest := by
        intro hmem
        apply hp
        apply (wireEnds_perm perm).mem_iff.mpr
        simp [wireEnds, rest, hmem]
      exact ⟨fun heq => hn (heq ▸ hm.1), fun heq => hn (heq ▸ hm.2)⟩
    · intro e he
      have hm := wireEnds_entry he
      have hn : q ∉ wireEnds rest := by
        intro hmem
        apply hq
        apply (wireEnds_perm perm).mem_iff.mpr
        simp [wireEnds, rest, hmem]
      exact ⟨fun heq => hn (heq ▸ hm.1), fun heq => hn (heq ▸ hm.2)⟩
  rw [Wire.compose_perm hw perm hd hc]
  exact last

/-- Surviving old endpoints are joined when their rule boundaries are joined. -/
theorem fire_boundary_to_boundary {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b) {i j : Nat} {p q : Port}
    (hi : i < treeSig.arity r.left + treeSig.arity r.right)
    (hj : j < treeSig.arity r.left + treeSig.arity r.right)
    (hp : N.wire (r.oldAux a b i) = some p)
    (hq : N.wire (r.oldAux a b j) = some q)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.boundary j))
    (pAway : ¬ (p.owner = some a ∨ p.owner = some b))
    (qAway : ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).wire p = some q := by
  have join (k : Nat) (hk : k < treeSig.arity r.left + treeSig.arity r.right) :
      (.port (r.oldAux a b k), Socket.boundary k) ∈ r.joins a b :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have old (k : Nat) (s : Port) (hs : N.wire (r.oldAux a b k) = some s) :
      initialWire N r a b (.port (r.oldAux a b k)) = some (.port s) := by
    have decode := hw.createdPort_none (b := b) hen.active.left (by rw [hs]; rfl)
    simp [initialWire, decode, hs]
  have ij : i ≠ j := by
    intro he
    subst j
    exact (wireOf_valid hr.1).no_fixed hlink
  have hl : initialWire N r a b (.boundary i) = some (.boundary j) := by
    simp [initialWire, hlink, Rule.embed]
  have result := compose_reconnect_two (initialWire_valid hw hr hen.active.left)
    (r.joins_linear (hen.active.ne hw.wiring))
    (initialWire_join_covered hw hr hen.left hen.right)
    (join i hi) (join j hj) (by intro he; exact ij (Socket.boundary.inj he))
    (old i p hp) hl (old j q hq)
    (r.port_not_join a b p pAway) (r.port_not_join a b q qAway)
  simp [fire, pAway, result]

end TreeCalculus.Ix.TC
