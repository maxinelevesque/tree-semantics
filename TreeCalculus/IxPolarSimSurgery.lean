/-
# Boundary replugging for constructor-fragment interaction surgery

`BoundaryPlug` records an old auxiliary, its RHS boundary socket and the
fresh port attached to that boundary. **`compose_replug_wire`** follows any
old wire through all such joins by replacing its endpoints. Old auxiliaries
may be wired directly to one another; the conclusion then replaces both
ends. **`fire_replug_wire`** specializes this account to an Ix firing once
its boundary links are described by plugs.

Not proved here. The plugs are structural surgery data, not a textual
simulation. The relation between endpoint replacement and textual output
substitution, the new syntax-site naming, and coverage of all reduct edges
still need rule-specific proofs.
-/
import TreeCalculus.IxPolarSimLoops

namespace TreeCalculus.Ix.Polar

/-- One socket elimination with a prescribed RHS partner. -/
structure BoundaryPlug (P : Type) where
  old : P
  socket : P
  fresh : P

def plugJoins {P : Type} (ps : List (BoundaryPlug P)) : List (P × P) :=
  ps.map (fun p => (p.old, p.socket))

/-- Follow endpoint replacements in the same order as the actual surgery. -/
def plugMap {P : Type} [DecidableEq P] : List (BoundaryPlug P) → P → P
  | [], z => z
  | p :: ps, z => plugMap ps (if z = p.old then p.fresh else z)

private theorem glue_replace_wire {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) {x y v p q : P} (hxy : x ≠ y) (hy : w y = some v)
    (hpq : w p = some q) (hpy : p ≠ y) (hqy : q ≠ y) :
    (Wire.glue w x y).1 (if p = x then v else p) =
      some (if q = x then v else q) := by
  by_cases hpx : p = x
  · subst p
    have hqx : q ≠ x := by intro he; subst q; exact hw.no_fixed hpq
    have hg := Wire.glue_reconnect hxy hpq hy hqy hqx
    have hgr := (Wire.glue_valid hw x y).reverse hg
    simpa only [ite_true, ite_eq_right hqx] using hgr
  · by_cases hqx : q = x
    · subst q
      have hg := Wire.glue_reconnect hxy (hw.reverse hpq) hy hpy hpx
      simpa only [ite_eq_right hpx, ite_true] using hg
    · simpa only [ite_eq_right hpx, ite_eq_right hqx] using
        Wire.glue_preserves hw hpq hpx hpy hqx hqy

private theorem plug_join_ends {P : Type} {p : BoundaryPlug P} {ps : List (BoundaryPlug P)}
    (hp : p ∈ ps) : p.old ∈ wireEnds (plugJoins ps) ∧ p.socket ∈ wireEnds (plugJoins ps) := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [plugJoins, wireEnds]
    · obtain ⟨ho, hs⟩ := ih hp
      exact ⟨by simp [plugJoins, wireEnds] at ho ⊢; exact .inr (.inr ho),
        by simp [plugJoins, wireEnds] at hs ⊢; exact .inr (.inr hs)⟩

/-- Follow an old wire through the entire list of replugging joins, including
old auxiliary-to-auxiliary wires whose two endpoints are both replaced. -/
theorem compose_replug_wire {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) (ps : List (BoundaryPlug P))
    (hd : (wireEnds (plugJoins ps)).Nodup)
    (hb : ∀ p ∈ ps, w p.socket = some p.fresh)
    (hout : ∀ p ∈ ps, ∀ q ∈ ps, p.fresh ≠ q.old ∧ p.fresh ≠ q.socket)
    {p q : P} (hpq : w p = some q)
    (hp : ∀ x ∈ ps, p ≠ x.socket) (hq : ∀ x ∈ ps, q ≠ x.socket) :
    (Wire.compose w (plugJoins ps)).1 (plugMap ps p) = some (plugMap ps q) := by
  induction ps generalizing w p q with
  | nil => exact hpq
  | cons x xs ih =>
    obtain ⟨hxo, hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨hxs, hdt⟩ := List.nodup_cons.mp hd'
    have hxy : x.old ≠ x.socket := fun he => hxo (by simp [he])
    have hfirst := glue_replace_wire hw hxy (hb x (by simp)) hpq
      (hp x (by simp)) (hq x (by simp))
    have hbt : ∀ z ∈ xs, (Wire.glue w x.old x.socket).1 z.socket = some z.fresh := by
      intro z hz
      have hzm := (plug_join_ends hz).2
      have hzold : z.socket ≠ x.old := fun he =>
        hxo (List.mem_cons_of_mem _ (he ▸ hzm))
      have hzsocket : z.socket ≠ x.socket := fun he => hxs (he ▸ hzm)
      have hzf := hout z (by simp [hz]) x (by simp)
      exact Wire.glue_preserves hw (hb z (by simp [hz])) hzold hzsocket hzf.1 hzf.2
    have hpt : ∀ z ∈ xs, (if p = x.old then x.fresh else p) ≠ z.socket := by
      intro z hz
      split
      · exact (hout x (by simp) z (by simp [hz])).2
      · exact hp z (by simp [hz])
    have hqt : ∀ z ∈ xs, (if q = x.old then x.fresh else q) ≠ z.socket := by
      intro z hz
      split
      · exact (hout x (by simp) z (by simp [hz])).2
      · exact hq z (by simp [hz])
    exact ih (Wire.glue_valid hw x.old x.socket) hdt hbt
      (fun z hz u hu => hout z (by simp [hz]) u (by simp [hu])) hfirst hpt hqt

private theorem plugMap_port {ps : List (BoundaryPlug Socket)}
    (hps : ∀ x ∈ ps, ∃ p q i, x.old = .port p ∧ x.fresh = .port q ∧ x.socket = .boundary i)
    (p : Port) : ∃ q, plugMap ps (.port p) = .port q := by
  induction ps generalizing p with
  | nil => exact ⟨p, rfl⟩
  | cons x xs ih =>
    obtain ⟨u, v, i, hu, hv, hi⟩ := hps x (by simp)
    by_cases hp : .port p = x.old
    · simpa only [plugMap, ite_eq_left hp, hv] using
        ih (fun x hx => hps x (by simp [hx])) v
    · simpa only [plugMap, ite_eq_right hp] using
        ih (fun x hx => hps x (by simp [hx])) p

/-- Transfer an old wire through a described Ix boundary surgery. The two
replugged endpoints must survive the final removal of the active pair.
No non-adjacency premise is imposed on the old boundary endpoints. -/
theorem fire_replug_wire {M : Net netsSignature} (hm : WF M)
    {r : Rule netsSignature} {a b : Name} (hr : r.WellFormed) (he : Enabled M r a b)
    (ps : List (BoundaryPlug Socket)) (hj : plugJoins ps = r.joins a b)
    (hb : ∀ x ∈ ps, initialWire M r a b x.socket = some x.fresh)
    (hout : ∀ x ∈ ps, ∀ y ∈ ps, x.fresh ≠ y.old ∧ x.fresh ≠ y.socket)
    (hps : ∀ x ∈ ps, ∃ p q i, x.old = .port p ∧ x.fresh = .port q ∧ x.socket = .boundary i)
    {p q p' q' : Port} (hpq : M.wire p = some q)
    (hp : plugMap ps (.port p) = .port p') (hq : plugMap ps (.port q) = .port q')
    (hpout : ¬ (p'.owner = some a ∨ p'.owner = some b)) :
    (fire M r a b).wire p' = some q' := by
  have hinit : initialWire M r a b (.port p) = some (.port q) := by
    simp [initialWire, hm.createdPort_none (b := b) (p := p) he.active.left (by simp [hpq]), hpq]
  have avoid : ∀ (z : Port), ∀ x ∈ ps, Socket.port z ≠ x.socket := by
    intro z x hx
    obtain ⟨_, _, i, _, _, hi⟩ := hps x hx
    rw [hi]
    intro h; cases h
  have hwire := compose_replug_wire (initialWire_valid hm hr (b := b) he.active.left) ps
    (hj ▸ r.joins_linear (he.active.ne hm.wiring)) hb hout hinit (avoid p) (avoid q)
  rw [hj, hp, hq] at hwire
  simp only [fire, ite_eq_right hpout, hwire]

end TreeCalculus.Ix.Polar
