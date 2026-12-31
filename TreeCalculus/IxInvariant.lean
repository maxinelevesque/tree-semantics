/-
# Name and support invariants of interaction-net firing

**`fire_tidy`** preserves the ancestry antichain and **`fire_finite`**
preserves finite agent support. **`fire_agents_commute`** proves equality
of the entire agent stores after two disjoint firings, including all canonical
names and kinds. No polarity or auxiliary-adjacency restriction is used.
`initialWire_valid` proves that fresh RHS insertion preserves the involution;
`fire_composed_valid` preserves it through all joins. `fire_composed_support`
gives exact socket support after eliminating the linear covered interface.

Not proved here. Final projection to net ports and full `WF` preservation
are proved in `IxFiring`. Equality of the wire stores and loop counts after
two net firings is established in `IxCommutation`; `IxConfluence` assembles
the diamond. Agent-store equality alone is not confluence.
The explicit finite-support witness is ready for a later agent-count ledger.
-/
import TreeCalculus.IxTable

namespace TreeCalculus.Ix

/-- Sequential elimination removes precisely its listed endpoints, provided
the endpoints are distinct and initially covered. -/
theorem Wire.compose_support {P : Type} [DecidableEq P] {w : Wire P}
    (hw : Wire.Valid w) (js : List (P × P)) (hd : (wireEnds js).Nodup)
    (hc : ∀ p ∈ wireEnds js, (w p).isSome) (z : P) :
    ((Wire.compose w js).1 z).isSome ↔ (w z).isSome ∧ z ∉ wireEnds js := by
  induction js generalizing w with
  | nil => simp [Wire.compose, wireEnds]
  | cons e js ih =>
    rcases e with ⟨x, y⟩
    have hd' : x ≠ y ∧ x ∉ wireEnds js ∧ y ∉ wireEnds js ∧ (wireEnds js).Nodup := by
      simpa only [wireEnds, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hd
    have hx := hc x (by simp [wireEnds])
    have hy := hc y (by simp [wireEnds])
    have hc' : ∀ p ∈ wireEnds js, ((Wire.glue w x y).1 p).isSome := by
      intro p hp
      exact (Wire.glue_support hw hd'.1 hx hy p).2
        ⟨hc p (by simp [wireEnds, hp]),
          (fun e => hd'.2.1 (e ▸ hp)), (fun e => hd'.2.2.1 (e ▸ hp))⟩
    have hi := ih (Wire.glue_valid hw x y) hd'.2.2.2 hc'
    simp only [Wire.compose, hi, Wire.glue_support hw hd'.1 hx hy, wireEnds,
      List.mem_cons, not_or]
    exact ⟨fun ⟨⟨h, hx, hy⟩, hs⟩ => ⟨h, hx, hy, hs⟩,
      fun ⟨h, hx, hy, hs⟩ => ⟨⟨h, hx, hy⟩, hs⟩⟩

namespace Name

/-- Either parent is strictly smaller than the creation that remembers it. -/
theorem ne_made_right (a b : Name) (k : Nat) : b ≠ .made a b k := by
  intro e
  have h := congrArg weight e
  simp only [weight] at h
  omega

/-- Ancestry is transitive, retaining both parents of a creation. -/
theorem ancestors_trans {a b c : Name} (hab : a ∈ b.ancestors)
    (hbc : b ∈ c.ancestors) : a ∈ c.ancestors := by
  induction c with
  | base i =>
    have e : b = .base i := by simpa [ancestors] using hbc
    subst b
    exact hab
  | made c d k ihc ihd =>
    simp only [ancestors, List.mem_cons, List.mem_append] at hbc
    rcases hbc with e | h | h
    · subst b; exact hab
    · simp only [ancestors, List.mem_cons, List.mem_append]
      exact .inr (.inl (ihc h))
    · simp only [ancestors, List.mem_cons, List.mem_append]
      exact .inr (.inr (ihd h))

/-- A subname cannot be larger than the name containing it. -/
theorem weight_le_of_ancestor {a b : Name} (h : a ∈ b.ancestors) :
    a.weight ≤ b.weight := by
  induction b with
  | base i =>
    have e : a = .base i := by simpa [ancestors] using h
    subst a; exact Nat.le_refl _
  | made b c k ihb ihc =>
    simp only [ancestors, List.mem_cons, List.mem_append] at h
    rcases h with e | hb | hc
    · subst a; exact Nat.le_refl _
    · have := ihb hb; simp only [weight]; omega
    · have := ihc hc; simp only [weight]; omega

end Name

/-- No present name can be decoded as a future creation of a present pair. -/
theorem WF.createdIndex_none {S : Signature} {N : Net S} (h : WF N)
    {a b n : Name} (ha : (N.agents a).isSome) (hn : (N.agents n).isSome) :
    createdIndex a b n = none := by
  cases n with
  | base i => rfl
  | made c d k =>
    by_cases he : c = a ∧ d = b
    · rcases he with ⟨rfl, rfl⟩
      rw [h.fresh ha k] at hn
      cases hn
    · simp [createdIndex, he]

/-- A surviving old agent is read unchanged by `fire`. -/
theorem fire_agents_old {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} {a b n : Name} (ha : (N.agents a).isSome)
    (hn : (N.agents n).isSome) (hna : n ≠ a) (hnb : n ≠ b) :
    (fire N r a b).agents n = N.agents n := by
  simp [fire, hna, hnb, h.createdIndex_none ha hn]

/-- Canonical creation names read the indexed RHS kind exactly. -/
theorem fire_agents_created {S : Signature} (N : Net S) (r : Rule S)
    (a b : Name) (k : Nat) :
    (fire N r a b).agents (.made a b k) = r.rhs.kinds[k]? := by
  simp [fire, createdIndex, Ne.symm (Name.ne_made_left a b k),
    Ne.symm (Name.ne_made_right a b k)]

/-- Every present result agent is either an untouched old agent or an indexed
creation. This classification does not assume a well-formed RHS. -/
theorem fire_present_cases {S : Signature} {N : Net S} {r : Rule S}
    {a b n : Name} (hn : ((fire N r a b).agents n).isSome) :
    (n ≠ a ∧ n ≠ b ∧ (N.agents n).isSome) ∨
      ∃ k, n = .made a b k ∧ (r.rhs.kinds[k]?).isSome := by
  by_cases he : n = a ∨ n = b
  · simp [fire, he] at hn
  · have hne := not_or.mp he
    cases n with
    | base i => exact .inl ⟨hne.1, hne.2, by simpa [fire, he, createdIndex] using hn⟩
    | made c d k =>
      by_cases hcd : c = a ∧ d = b
      · rcases hcd with ⟨rfl, rfl⟩
        exact .inr ⟨k, rfl, by simpa only [fire_agents_created] using hn⟩
      · exact .inl ⟨hne.1, hne.2, by simpa [fire, he, createdIndex, hcd] using hn⟩

/-- Firing preserves the ancestry antichain, independently of the rule body. -/
theorem fire_tidy {S : Signature} {N : Net S} (h : WF N) {r : Rule S}
    {a b : Name} (ha : (N.agents a).isSome) (hb : (N.agents b).isSome) :
    Tidy (fire N r a b) := by
  intro x y hx hy hxy
  rcases fire_present_cases hx with ⟨hxa, hxb, hx⟩ | ⟨i, rfl, hx⟩
  · rcases fire_present_cases hy with ⟨hya, hyb, hy⟩ | ⟨j, rfl, hy⟩
    · exact h.tidy x y hx hy hxy
    · simp only [Name.ancestors, List.mem_cons, List.mem_append] at hxy
      rcases hxy with e | exa | exb
      · exact e
      · exact False.elim (hxa (h.tidy x a hx ha exa))
      · exact False.elim (hxb (h.tidy x b hx hb exb))
  · rcases fire_present_cases hy with ⟨hya, hyb, hy⟩ | ⟨j, rfl, hy⟩
    · have hay := Name.ancestors_trans (Name.left_mem_ancestors a b i) hxy
      have e := h.tidy a y ha hy hay
      exact False.elim (hya e.symm)
    · simp only [Name.ancestors, List.mem_cons, List.mem_append] at hxy
      rcases hxy with e | ea | eb
      · exact e
      · have hw := Name.weight_le_of_ancestor ea
        simp only [Name.weight] at hw
        omega
      · have hw := Name.weight_le_of_ancestor eb
        simp only [Name.weight] at hw
        omega

/-- The support after firing is the filtered old support followed by canonical
RHS names. This explicit witness is suitable for a later agent-count ledger. -/
theorem fire_finite {S : Signature} {N : Net S} (h : WF N) {r : Rule S}
    {a b : Name} (ha : (N.agents a).isSome) :
    ∃ names : List Name, ∀ n, ((fire N r a b).agents n).isSome ↔ n ∈ names := by
  obtain ⟨ns, hns⟩ := h.finite
  refine ⟨ns.filter (fun n => decide (n ≠ a ∧ n ≠ b)) ++
    (List.range r.rhs.kinds.length).map (Name.made a b), fun n => ?_⟩
  constructor
  · intro hn
    rcases fire_present_cases hn with ⟨hna, hnb, hn⟩ | ⟨k, rfl, hk⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨(hns n).1 hn, by simp [hna, hnb]⟩)
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr ?_, rfl⟩
      by_cases hlt : k < r.rhs.kinds.length
      · exact hlt
      · have he : r.rhs.kinds[k]? = none := List.getElem?_eq_none (by omega)
        rw [he] at hk
        cases hk
  · intro hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨hn, he⟩ := List.mem_filter.mp hn
      have hne : n ≠ a ∧ n ≠ b := by simpa using he
      have hold := (hns n).2 hn
      rw [fire_agents_old h ha hold hne.1 hne.2]
      exact hold
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      rw [fire_agents_created]
      have he := List.getElem?_eq_getElem (List.mem_range.mp hk)
      rw [he]
      rfl

/-- Decoder for the embedded RHS, with a separate temporary boundary. -/
def rhsDecode (a b : Name) : Socket → Option RPort
  | .boundary i => some (.boundary i)
  | .port p => createdPort a b p

theorem rhsDecode_embed {S : Signature} (r : Rule S) (a b : Name) (p : RPort) :
    rhsDecode a b (r.embed a b p) = some p := by
  cases p with
  | boundary i => rfl
  | cell k j => cases j <;> simp [rhsDecode, Rule.embed, Port.cell, createdPort, createdIndex]

theorem embed_rhsDecode {S : Signature} (r : Rule S) (a b : Name)
    (q : Socket) (p : RPort) (h : rhsDecode a b q = some p) : r.embed a b p = q := by
  cases q with
  | boundary i => cases h; rfl
  | port q =>
    cases q with
    | free i => cases h
    | principal n =>
      cases n with
      | base i => cases h
      | made c d k =>
        by_cases he : c = a ∧ d = b
        · rcases he with ⟨rfl, rfl⟩
          simp [rhsDecode, createdPort, createdIndex] at h
          subst p; rfl
        · simp [rhsDecode, createdPort, createdIndex, he] at h
    | auxiliary n i =>
      cases n with
      | base j => cases h
      | made c d k =>
        by_cases he : c = a ∧ d = b
        · rcases he with ⟨rfl, rfl⟩
          simp [rhsDecode, createdPort, createdIndex] at h
          subst p; rfl
        · simp [rhsDecode, createdPort, createdIndex, he] at h

/-- The old net on the larger socket space, with no temporary boundary. -/
def socketOld (w : Wire Port) : Wire Socket
  | .port p => (w p).map Socket.port
  | .boundary _ => none

theorem socketOld_valid {w : Wire Port} (h : Wire.Valid w) : Wire.Valid (socketOld w) := by
  have he : socketOld w = Wire.patch (fun _ => none) w Socket.port
      (fun q => match q with | .port p => some p | .boundary _ => none) := by
    funext q; cases q <;> rfl
  rw [he]
  apply Wire.patch_valid
  · constructor
    · intro p q hp; cases hp
    · intro p hp; cases hp
  · exact h
  · intro p; rfl
  · intro q p hp; cases q with
    | port q => cases hp; rfl
    | boundary i => cases hp
  · intro p; rfl

/-- Every port of a fresh canonical cell is absent from the old wiring. -/
theorem WF.wire_created_none {S : Signature} {N : Net S} (h : WF N)
    {a b : Name} (ha : (N.agents a).isSome) (k j : Nat) :
    N.wire (Port.cell (.made a b k) j) = none := by
  cases e : N.wire (Port.cell (.made a b k) j) with
  | none => rfl
  | some q =>
    have hp := (h.coverage (Port.cell (.made a b k) j)).1 (by simp [e])
    cases j <;> simp [Port.cell, HasPort, h.fresh ha k] at hp

/-- Inserting the renamed RHS before socket elimination preserves the wire
involution. Fresh names ensure that no old wire is hidden by insertion. -/
theorem initialWire_valid {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome) :
    Wire.Valid (initialWire N r a b) := by
  have he : initialWire N r a b = Wire.patch (socketOld N.wire)
      (wireOf r.rhs.links) (r.embed a b) (rhsDecode a b) := by
    funext q
    cases q with
    | boundary i => rfl
    | port p => cases hc : createdPort a b p <;>
        simp [initialWire, Wire.patch, rhsDecode, socketOld, hc]
  rw [he]
  apply Wire.patch_valid (socketOld_valid h.wiring) hr.wiring.1
    (r.embed a b) (rhsDecode a b) (rhsDecode_embed r a b) (embed_rhsDecode r a b)
  intro p
  cases p with
  | boundary i => rfl
  | cell k j => simp [Rule.embed, socketOld, h.wire_created_none ha k j]

/-- All socket eliminations preserve the involution, even if a join creates
one or more closed loops. Projection back to live net ports is a further step. -/
theorem fire_composed_valid {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome) :
    Wire.Valid (Wire.compose (initialWire N r a b) (r.joins a b)).1 :=
  Wire.compose_valid (initialWire_valid h hr ha) _

/-- Membership in a finite paired endpoint enumeration. -/
theorem wireEnds_map_mem {I P : Type} (xs : List I) (f g : I → P) (z : P) :
    z ∈ wireEnds (xs.map (fun i => (f i, g i))) ↔
      ∃ i ∈ xs, z = f i ∨ z = g i := by
  induction xs with
  | nil => simp [wireEnds]
  | cons i xs ih => simp [wireEnds, ih, or_and_right, exists_or, or_assoc]

/-- Two disjoint injective endpoint families give a linear join list. -/
theorem wireEnds_map_nodup {I P : Type} (xs : List I) (f g : I → P)
    (hx : xs.Nodup) (hf : ∀ i j, f i = f j → i = j)
    (hg : ∀ i j, g i = g j → i = j) (hfg : ∀ i j, f i ≠ g j) :
    (wireEnds (xs.map (fun i => (f i, g i)))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    have hx' := List.nodup_cons.mp hx
    simp only [List.map_cons, wireEnds, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hfg i i, ?_⟩, ?_, ih hx'.2⟩
    · intro h
      obtain ⟨j, hj, he⟩ := (wireEnds_map_mem xs f g (f i)).mp h
      rcases he with he | he
      · exact hx'.1 (hf i j he ▸ hj)
      · exact hfg i j he
    · intro h
      obtain ⟨j, hj, he⟩ := (wireEnds_map_mem xs f g (g i)).mp h
      rcases he with he | he
      · exact hfg j i he.symm
      · exact hx'.1 (hg i j he ▸ hj)

/-- Distinct agents have distinct old boundary ports. -/
theorem Rule.oldAux_injective {S : Signature} (r : Rule S) {a b : Name}
    (hab : a ≠ b) (i j : Nat) (he : r.oldAux a b i = r.oldAux a b j) : i = j := by
  by_cases hi : i < S.arity r.left <;> by_cases hj : j < S.arity r.left <;>
    simp [Rule.oldAux, hi, hj] at he
  · exact he
  · exact False.elim (hab he.1)
  · exact False.elim (hab he.1.symm)
  · omega

/-- Every interface socket is eliminated once, on both sides of the join. -/
theorem Rule.joins_linear {S : Signature} (r : Rule S) {a b : Name} (hab : a ≠ b) :
    (wireEnds (r.joins a b)).Nodup := by
  apply wireEnds_map_nodup _ _ _ List.nodup_range
  · intro i j he; exact r.oldAux_injective hab i j (Socket.port.inj he)
  · intro i j he; exact Socket.boundary.inj he
  · intro i j he; cases he

/-- Explicit membership in the join interface, independent of wire partners. -/
theorem Rule.mem_join_ends {S : Signature} (r : Rule S) (a b : Name) (q : Socket) :
    q ∈ wireEnds (r.joins a b) ↔
      ∃ i, i < S.arity r.left + S.arity r.right ∧
        (q = .port (r.oldAux a b i) ∨ q = .boundary i) := by
  simpa only [Rule.joins, List.mem_range] using
    wireEnds_map_mem (List.range (S.arity r.left + S.arity r.right))
      (fun i => Socket.port (r.oldAux a b i)) Socket.boundary q

/-- Boundary slots of a checked RHS are exactly its declared interface. -/
theorem Rule.boundary_mem_ports {S : Signature} (r : Rule S) (i : Nat) :
    RPort.boundary i ∈ r.ports ↔ i < S.arity r.left + S.arity r.right := by
  simp only [Rule.ports, List.mem_append, List.mem_map, List.mem_range,
    RPort.boundary.injEq, exists_eq_right, List.mem_flatMap]
  constructor
  · intro h
    rcases h with h | ⟨k, hk, h⟩
    · exact h
    · cases he : r.rhs.kinds[k]? <;> simp [he] at h
  · exact Or.inl

/-- Every socket that will be joined is initially covered. This includes
old auxiliary-to-auxiliary connections and self-annihilation rules. -/
theorem initialWire_join_covered {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (q : Socket) (hq : q ∈ wireEnds (r.joins a b)) : (initialWire N r a b q).isSome := by
  obtain ⟨i, hi, he⟩ := (r.mem_join_ends a b q).mp hq
  have hpa : (N.agents a).isSome := by simp [ha]
  have hpb : (N.agents b).isSome := by simp [hb]
  rcases he with rfl | rfl
  · by_cases hil : i < S.arity r.left
    · have hd : createdPort a b (.auxiliary a i) = none := by
        simp [createdPort, h.createdIndex_none hpa hpa]
      simp only [Rule.oldAux, ite_eq_left hil, initialWire, hd, Option.isSome_map]
      exact (h.coverage _).2 ⟨r.left, ha, hil⟩
    · have hd : createdPort a b (.auxiliary b (i - S.arity r.left)) = none := by
        simp [createdPort, h.createdIndex_none hpa hpb]
      simp only [Rule.oldAux, ite_eq_right hil, initialWire, hd, Option.isSome_map]
      exact (h.coverage _).2 ⟨r.right, hb, by omega⟩
  · simpa only [initialWire, Option.isSome_map] using
      (hr.wiring.2 (.boundary i)).2 ((r.boundary_mem_ports i).2 hi)

/-- Exact remaining socket support after a well-formed firing interface is
eliminated. This is the support form of the finite execution formula. -/
theorem fire_composed_support {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hab : a ≠ b) (q : Socket) :
    ((Wire.compose (initialWire N r a b) (r.joins a b)).1 q).isSome ↔
      (initialWire N r a b q).isSome ∧ q ∉ wireEnds (r.joins a b) :=
  Wire.compose_support (initialWire_valid h hr (by simp [ha])) _
    (r.joins_linear hab) (initialWire_join_covered h hr ha hb) q

/-- A name cannot be a creation of two events with different first parents. -/
theorem createdIndex_exclusive {a b c d n : Name} {k : Nat}
    (hac : a ≠ c) (hn : createdIndex a b n = some k) : createdIndex c d n = none := by
  cases n with
  | base i => cases hn
  | made x y j =>
    by_cases he : x = a ∧ y = b
    · rcases he with ⟨rfl, rfl⟩
      simp [createdIndex, hac]
    · simp [createdIndex, he] at hn

/-- **Disjoint firings commute on the entire agent store**, including all
canonical names and their kinds. Wiring and scalar counts are separate goals. -/
theorem fire_agents_commute {S : Signature} {N : Net S} (h : WF N)
    (r s : Rule S) {a b c d : Name}
    (ha : (N.agents a).isSome) (hb : (N.agents b).isSome)
    (hc : (N.agents c).isSome) (hd : (N.agents d).isSome)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (n : Name) :
    (fire (fire N r a b) s c d).agents n = (fire (fire N s c d) r a b).agents n := by
  have hca := h.createdIndex_none hc ha (b := d)
  have hcb := h.createdIndex_none hc hb (b := d)
  have hac' := h.createdIndex_none ha hc (b := b)
  have had' := h.createdIndex_none ha hd (b := b)
  by_cases hn : n = a ∨ n = b
  · rcases hn with rfl | rfl <;> simp [fire, hca, hcb, hac, had, hbc, hbd]
  by_cases hm : n = c ∨ n = d
  · rcases hm with rfl | rfl <;>
      simp [fire, hac', had', Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hbd]
  cases hix : createdIndex a b n with
  | none => cases hiy : createdIndex c d n <;> simp [fire, hn, hm, hix, hiy]
  | some k =>
    have hiy := createdIndex_exclusive (c := c) (d := d) hac hix
    simp [fire, hn, hm, hix, hiy]

end TreeCalculus.Ix
