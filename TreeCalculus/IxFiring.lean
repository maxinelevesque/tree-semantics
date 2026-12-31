/-
# Well-formedness preservation by general interaction-net firing

**`fire_wf`** proves that firing any well-formed RHS at a present principal
pair preserves all four net invariants: finite support, fixed-point-free
involutive wiring, exact port coverage, and canonical-name tidiness.
**`Step.wf`** and **`Steps.wf`** lift this to checked tables and finite runs.
Temporary boundaries and removed auxiliary ports disappear; the old principal
wire survives composition until the final projection removes it.
**`fire_preserves_old_wire`** preserves every old wire with surviving ends.
No polarity, non-adjacency, acyclicity, or termination assumption is used.

Not proved here. Equality of two distinct firings in opposite orders is
established in `IxCommutation` using the tagged common store and intermediate
projection comparison. This module proves preservation, not that equality.
-/
import TreeCalculus.IxInvariant

namespace TreeCalculus.Ix

/-- A cell slot is permitted exactly when its cell exists and its slot is
within the principal-plus-auxiliary arity. -/
theorem Rule.cell_mem_ports {S : Signature} (r : Rule S) (k j : Nat) :
    RPort.cell k j ∈ r.ports ↔
      ∃ α, r.rhs.kinds[k]? = some α ∧ j < S.arity α + 1 := by
  rw [Rule.ports, List.mem_append]
  constructor
  · intro h
    rcases h with hb | hc
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hb
      cases he
    · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hc
      cases he : r.rhs.kinds[i]? with
      | none => simp [he] at hp
      | some α =>
        have hp' : j < S.arity α + 1 ∧ i = k := by simpa [he] using hp
        rcases hp' with ⟨hj, rfl⟩
        exact ⟨α, he, hj⟩
  · rintro ⟨α, hα, hj⟩
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨k, ?_, ?_⟩
    · obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hα
      exact List.mem_range.mpr hk
    · simp [hα, hj]

/-- Away from the removed pair, the inserted socket store covers exactly the
ports of the resulting agent store. -/
theorem initialWire_port_support {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) (a b : Name) (p : Port)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    (initialWire N r a b (.port p)).isSome ↔ HasPort (fire N r a b) p := by
  have rhs := hr.wiring.2
  cases p with
  | free i => simpa [initialWire, createdPort, HasPort, fire] using h.coverage (.free i)
  | principal n =>
    have hn : n ≠ a ∧ n ≠ b := by simpa [Port.owner] using hp
    cases hc : createdIndex a b n with
    | none =>
      simpa [initialWire, createdPort, hc, fire, HasPort, hn.1, hn.2] using
        h.coverage (.principal n)
    | some k =>
      simp only [initialWire, createdPort, hc, Option.map_some, Option.isSome_map,
        rhs, Rule.cell_mem_ports, HasPort, fire, hn.1, hn.2, or_self, ite_false]
      cases he : r.rhs.kinds[k]? <;> simp
  | auxiliary n i =>
    have hn : n ≠ a ∧ n ≠ b := by simpa [Port.owner] using hp
    cases hc : createdIndex a b n with
    | none =>
      simpa [initialWire, createdPort, hc, fire, HasPort, hn.1, hn.2] using
        h.coverage (.auxiliary n i)
    | some k =>
      simp only [initialWire, createdPort, hc, Option.map_some, Option.isSome_map,
        rhs, Rule.cell_mem_ports, HasPort, fire, hn.1, hn.2, or_self, ite_false]
      exact ⟨fun ⟨α, he, hi⟩ => ⟨α, he, by omega⟩,
        fun ⟨α, he, hi⟩ => ⟨α, he, by omega⟩⟩

/-- External ports owned by neither removed agent are never join endpoints. -/
theorem Rule.port_not_join {S : Signature} (r : Rule S) (a b : Name) (p : Port)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    Socket.port p ∉ wireEnds (r.joins a b) := by
  intro hj
  obtain ⟨i, hi, he⟩ := (r.mem_join_ends a b (.port p)).mp hj
  rcases he with he | he
  · have ep : p = r.oldAux a b i := Socket.port.inj he
    subst p
    unfold Rule.oldAux at hp
    split at hp <;> simp [Port.owner] at hp
  · cases he

/-- Exact coverage of surviving net ports in the composed socket store. -/
theorem composed_port_support {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hab : a ≠ b) (p : Port) (hp : ¬ (p.owner = some a ∨ p.owner = some b)) :
    ((Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p)).isSome ↔
      HasPort (fire N r a b) p := by
  rw [fire_composed_support h hr ha hb hab]
  simp only [r.port_not_join a b p hp, not_false_eq_true, and_true]
  exact initialWire_port_support h hr a b p hp

/-- The temporary RHS boundary has entirely disappeared after composition. -/
theorem composed_boundary_none {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hab : a ≠ b) (i : Nat) :
    (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.boundary i) = none := by
  cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.boundary i) with
  | none => rfl
  | some q =>
    obtain ⟨hi, hn⟩ := (fire_composed_support h hr ha hb hab (.boundary i)).mp
      (by simp [he])
    have hi' : i < S.arity r.left + S.arity r.right :=
      (r.boundary_mem_ports i).mp ((hr.wiring.2 _).mp (by simpa [initialWire] using hi))
    exact False.elim (hn ((r.mem_join_ends a b _).mpr ⟨i, hi', .inr rfl⟩))

/-- Principal ports are not boundary sockets. -/
theorem Rule.principal_not_join {S : Signature} (r : Rule S) (a b n : Name) :
    Socket.port (.principal n) ∉ wireEnds (r.joins a b) := by
  intro hj
  obtain ⟨i, hi, he⟩ := (r.mem_join_ends a b _).mp hj
  rcases he with he | he
  · unfold Rule.oldAux at he
    split at he <;> cases he
  · cases he

/-- Socket elimination leaves the old principal-to-principal wire untouched. -/
theorem composed_principals {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) :
    (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port (.principal a)) =
      some (.port (.principal b)) := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  apply Wire.compose_preserves (initialWire_valid h hr hpa)
  · simp [initialWire, createdPort, h.createdIndex_none hpa hpa, hj]
  · intro e he
    obtain ⟨i, hi, he⟩ := List.mem_map.mp he
    subst e
    constructor
    · unfold Rule.oldAux; split <;> intro eq <;> cases eq
    · intro eq; cases eq
  · intro e he
    obtain ⟨i, hi, he⟩ := List.mem_map.mp he
    subst e
    constructor
    · unfold Rule.oldAux; split <;> intro eq <;> cases eq
    · intro eq; cases eq

/-- All old auxiliary ports of the removed agents are absent after the join,
including out-of-arity ports (which were already absent). -/
theorem composed_removed_auxiliary_none {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hab : a ≠ b) (n : Name) (i : Nat) (hn : n = a ∨ n = b) :
    (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port (.auxiliary n i)) = none := by
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpn : (N.agents n).isSome := by rcases hn with rfl | rfl <;> simp [ha, hb]
  cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port (.auxiliary n i)) with
  | none => rfl
  | some q =>
    obtain ⟨hi, hnot⟩ := (fire_composed_support h hr ha hb hab (.port (.auxiliary n i))).mp (by simp [he])
    have hold : (N.wire (.auxiliary n i)).isSome := by
      simpa [initialWire, createdPort, h.createdIndex_none hpa hpn] using hi
    obtain ⟨α, hα, harity⟩ := (h.coverage _).mp hold
    apply False.elim
    apply hnot
    rcases hn with hn | hn
    · subst n
      have e : α = r.left := Option.some.inj (hα.symm.trans ha)
      subst α
      apply (r.mem_join_ends a b _).mpr
      exact ⟨i, by omega, .inl (by simp [Rule.oldAux, harity])⟩
    · subst n
      have e : α = r.right := Option.some.inj (hα.symm.trans hb)
      subst α
      apply (r.mem_join_ends a b _).mpr
      refine ⟨S.arity r.left + i, by omega, .inl ?_⟩
      simp [Rule.oldAux, Nat.not_lt.mpr (Nat.le_add_right _ _)]

/-- A surviving port cannot be wired to a removed port or temporary socket. -/
theorem composed_target_external {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) (hab : a ≠ b)
    {p : Port} {q : Socket} (hp : ¬ (p.owner = some a ∨ p.owner = some b))
    (he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) = some q) :
    ∃ t, q = .port t ∧ ¬ (t.owner = some a ∨ t.owner = some b) := by
  have hv := fire_composed_valid h hr (a := a) (b := b) (by simp [ha])
  have hreverse := hv.reverse he
  cases q with
  | boundary i =>
    rw [composed_boundary_none h hr ha hb hab i] at hreverse
    cases hreverse
  | port t =>
    refine ⟨t, rfl, ?_⟩
    intro ht
    cases t with
    | free i => simp [Port.owner] at ht
    | auxiliary n i =>
      have hn : n = a ∨ n = b := by simpa [Port.owner] using ht
      rw [composed_removed_auxiliary_none h hr ha hb hab n i hn] at hreverse
      cases hreverse
    | principal n =>
      have hn : n = a ∨ n = b := by simpa [Port.owner] using ht
      have habwire := composed_principals h hr ha hb hj
      rcases hn with hn | hn
      · subst n
        have ep : p = .principal b := Socket.port.inj (Option.some.inj (hreverse.symm.trans habwire))
        subst p; simp [Port.owner] at hp
      · subst n
        have ep : p = .principal a := Socket.port.inj
          (Option.some.inj (hreverse.symm.trans (hv.reverse habwire)))
        subst p; simp [Port.owner] at hp

/-- The final projection, including deletion of the active principal wire,
preserves fixed-point-free involutive wiring. -/
theorem fire_wiring {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) :
    Wire.Valid (fire N r a b).wire := by
  have hab : a ≠ b := (ActivePair.mk (by simp [ha]) (by simp [hb]) hj).ne h.wiring
  have hv := fire_composed_valid h hr (a := a) (b := b) (by simp [ha])
  constructor
  · intro p q hpq
    by_cases hp : p.owner = some a ∨ p.owner = some b
    · simp [fire, hp] at hpq
    cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
    | none => simp [fire, hp, he] at hpq
    | some t =>
      cases t with
      | boundary i => simp [fire, hp, he] at hpq
      | port t =>
        have et : t = q := Option.some.inj (by simpa [fire, hp, he] using hpq)
        subst t
        obtain ⟨u, eu, hu⟩ := composed_target_external h hr ha hb hj hab hp he
        have eu' : q = u := Socket.port.inj eu
        subst u
        simp [fire, hu, hv.reverse he]
  · intro p hpp
    by_cases hp : p.owner = some a ∨ p.owner = some b
    · simp [fire, hp] at hpp
    cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
    | none => simp [fire, hp, he] at hpp
    | some t =>
      cases t with
      | boundary i => simp [fire, hp, he] at hpp
      | port t =>
        have et : t = p := Option.some.inj (by simpa [fire, hp, he] using hpp)
        subst t
        exact hv.no_fixed he

/-- No port is owned by one of the removed agents in the resulting store. -/
theorem fire_removed_hasPort {S : Signature} (N : Net S) (r : Rule S) (a b : Name)
    (p : Port) (hp : p.owner = some a ∨ p.owner = some b) :
    ¬ HasPort (fire N r a b) p := by
  cases p with
  | free i => simp [Port.owner] at hp
  | principal n =>
    have hn : n = a ∨ n = b := by simpa [Port.owner] using hp
    simp [HasPort, fire, hn]
  | auxiliary n i =>
    have hn : n = a ∨ n = b := by simpa [Port.owner] using hp
    simp [HasPort, fire, hn]

/-- Exact port coverage is preserved by a checked, enabled firing. -/
theorem fire_coverage {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) (p : Port) :
    ((fire N r a b).wire p).isSome ↔ HasPort (fire N r a b) p := by
  have hab : a ≠ b := (ActivePair.mk (by simp [ha]) (by simp [hb]) hj).ne h.wiring
  by_cases hp : p.owner = some a ∨ p.owner = some b
  · constructor
    · intro hi
      have he : (fire N r a b).wire p = none := by simp [fire, hp]
      rw [he] at hi
      cases hi
    · intro hi; exact False.elim (fire_removed_hasPort N r a b p hp hi)
  · have hc := composed_port_support h hr ha hb hab p hp
    cases he : (Wire.compose (initialWire N r a b) (r.joins a b)).1 (.port p) with
    | none => simpa [fire, hp, he] using hc
    | some t =>
      cases t with
      | boundary i =>
        obtain ⟨u, eu, _⟩ := composed_target_external h hr ha hb hj hab hp he
        cases eu
      | port t => simpa [fire, hp, he] using hc

/-- **Every well-formed enabled RHS preserves all net invariants.** No
polarity, non-adjacency, acyclicity, or normalization hypothesis is used. -/
theorem fire_wf {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hj : N.wire (.principal a) = some (.principal b)) : WF (fire N r a b) :=
  ⟨fire_finite h (by simp [ha]), fire_wiring h hr ha hb hj,
    fire_coverage h hr ha hb hj, fire_tidy h (by simp [ha]) (by simp [hb])⟩

/-- **Checked tables preserve `WF` under a single step.** -/
theorem Step.wf {S : Signature} {T : Table S} (ht : WellFormed T)
    {N M : Net S} (hw : WF N) (hs : Step T N M) : WF M := by
  cases hs with
  | fire hr ha hb hj _ => exact fire_wf hw (ht _ hr) ha hb hj

/-- Checked tables preserve all net invariants along exact-length runs. -/
theorem Steps.wf {S : Signature} {T : Table S} (ht : WellFormed T)
    {N M : Net S} {n : Nat} (hw : WF N) (hs : Steps T N n M) : WF M := by
  induction hs with
  | refl => exact hw
  | step s _ ih => exact ih (s.wf ht hw)

/-- A wired old port belongs to no future creation of a present agent. -/
theorem WF.createdPort_none {S : Signature} {N : Net S} (h : WF N)
    {a b : Name} (ha : (N.agents a).isSome) {p : Port} (hp : (N.wire p).isSome) :
    createdPort a b p = none := by
  have hc := (h.coverage p).mp hp
  cases p with
  | free i => rfl
  | principal n => simp [createdPort, h.createdIndex_none ha hc]
  | auxiliary n i =>
    obtain ⟨α, hn, _⟩ := hc
    have hpn : (N.agents n).isSome := by simp [hn]
    simp [createdPort, h.createdIndex_none ha hpn]

/-- **Every old wire whose ends survive the firing is unchanged.** Other
wires may run through arbitrary adjacent auxiliary interfaces or close loops. -/
theorem fire_preserves_old_wire {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : (N.agents a).isSome) {p q : Port} (hpq : N.wire p = some q)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b))
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    (fire N r a b).wire p = some q := by
  have hinit : initialWire N r a b (.port p) = some (.port q) := by
    simp [initialWire, h.createdPort_none (b := b) (p := p) ha (by simp [hpq]), hpq]
  have avoid : ∀ (z : Port), ¬ (z.owner = some a ∨ z.owner = some b) →
      ∀ e ∈ r.joins a b, Socket.port z ≠ e.1 ∧ Socket.port z ≠ e.2 := by
    intro z hz e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    constructor
    · intro eq
      have ez : z = r.oldAux a b i := Socket.port.inj eq
      subst z
      unfold Rule.oldAux at hz
      split at hz <;> simp [Port.owner] at hz
    · intro eq; cases eq
  have he := Wire.compose_preserves (initialWire_valid h hr ha) hinit
    (r.joins a b) (avoid p hp) (avoid q hq)
  simp [fire, hp, he]

end TreeCalculus.Ix
