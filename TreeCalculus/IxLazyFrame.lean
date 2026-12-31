/-
# Signature-independent local replacement certificates for lazy regions

`LocalChange` generalizes the eager region certificate to any signature.
**`LocalChange.trans`** composes exact replacements, including their external
wires, interfaces, and counted loops. **`LocalChange.map`** transports a
certificate along an arity-preserving signature map; `of_eager` imports the
existing eager certificates instead of reproving eager simulations.
**`fire_local_change`** records the exact effect of an actual firing, with
loop preservation supplied as an independently checked premise.

Not proved here. These certificates alone do not construct an evaluation,
force a suspension, or imply that the surrounding context terminates.
-/
import TreeCalculus.IxLazy
import TreeCalculus.IxTreeCompose

namespace TreeCalculus.Ix.Lazy

/-- Exact support replacement and preservation of the external graph.
The definition works over any signature, including `lazySig`. -/
structure LocalChange {S : Signature} (N G : Net S) (before after : List Name) : Prop where
  removed : ∀ a ∈ before, a ∉ after → G.agents a = none
  present : ∀ a ∈ after, (G.agents a).isSome
  fresh : ∀ a ∈ after, a ∉ before → N.agents a = none
  agents : ∀ a, a ∉ before → a ∉ after → G.agents a = N.agents a
  wires : ∀ p q, N.wire p = some q →
    (∀ a ∈ before, p.owner ≠ some a) →
    (∀ a ∈ before, q.owner ≠ some a) → G.wire p = some q
  interface : G.interface = N.interface
  loops : G.loops = N.loops

/-- A covered old port cannot belong to an absent cell, in any signature. -/
theorem owner_ne_absent {S : Signature} {N : Net S} (hw : WF N) {p : Port}
    (hp : (N.wire p).isSome) {a : Name} (ha : N.agents a = none) :
    p.owner ≠ some a := by
  intro he
  have hc := (hw.coverage p).mp hp
  cases p with
  | free i => cases he
  | principal b =>
    have eb : b = a := Option.some.inj he
    subst b
    change (N.agents a).isSome at hc
    rw [ha] at hc
    cases hc
  | auxiliary b i =>
    have eb : b = a := Option.some.inj he
    subst b
    obtain ⟨k, hk, _⟩ := hc
    rw [ha] at hk
    cases hk

/-- Existing eager certificates have exactly the same fields. -/
theorem LocalChange.of_eager {N G : Net TC.treeSig} {bs as : List Name}
    (h : TC.LocalChange N G bs as) : LocalChange N G bs as :=
  ⟨h.removed, h.present, h.fresh, h.agents, h.wires, h.interface, h.loops⟩

/-- Signature maps retain names, wires, interfaces, and scalar accounting. -/
theorem LocalChange.map {S U : Signature} {N G : Net S} {bs as : List Name}
    (h : LocalChange N G bs as) (f : Polar.Morphism S U) :
    LocalChange (f.net N) (f.net G) bs as := by
  constructor
  · intro a ha hn
    simp [Polar.Morphism.net, h.removed a ha hn]
  · intro a ha
    simpa [Polar.Morphism.net] using h.present a ha
  · intro a ha hn
    simp [Polar.Morphism.net, h.fresh a ha hn]
  · intro a ha hn
    change (G.agents a).map f.kind = (N.agents a).map f.kind
    rw [h.agents a ha hn]
  · exact h.wires
  · exact h.interface
  · exact h.loops

/-- Support order and multiplicity do not affect a replacement certificate. -/
theorem LocalChange.congr {S : Signature} {N G : Net S} {bs as bs' as' : List Name}
    (h : LocalChange N G bs as) (hb : ∀ c, c ∈ bs ↔ c ∈ bs')
    (ha : ∀ c, c ∈ as ↔ c ∈ as') : LocalChange N G bs' as' := by
  constructor
  · intro c hc hn
    exact h.removed c ((hb c).mpr hc) (fun hh => hn ((ha c).mp hh))
  · intro c hc
    exact h.present c ((ha c).mpr hc)
  · intro c hc hn
    exact h.fresh c ((ha c).mpr hc) (fun hh => hn ((hb c).mp hh))
  · intro c hc hn
    exact h.agents c (fun hh => hc ((hb c).mp hh)) (fun hh => hn ((ha c).mp hh))
  · intro p q hpq hp hq
    exact h.wires p q hpq (fun c hc => hp c ((hb c).mp hc))
      (fun c hc => hq c ((hb c).mp hc))
  · exact h.interface
  · exact h.loops

/-- Explicitly retained, present cells can be added to both supports. -/
theorem LocalChange.keep {S : Signature} {N G : Net S} {bs as kept : List Name}
    (h : LocalChange N G bs as) (hp : ∀ c ∈ kept, (G.agents c).isSome) :
    LocalChange N G (bs ++ kept) (as ++ kept) := by
  constructor
  · intro c hc hn
    rcases List.mem_append.mp hc with hb | hk
    · exact h.removed c hb (fun hh => hn (List.mem_append_left _ hh))
    · exact False.elim (hn (List.mem_append_right _ hk))
  · intro c hc
    rcases List.mem_append.mp hc with hb | hk
    · exact h.present c hb
    · exact hp c hk
  · intro c hc hn
    rcases List.mem_append.mp hc with hb | hk
    · exact h.fresh c hb (fun hh => hn (List.mem_append_left _ hh))
    · exact False.elim (hn (List.mem_append_right _ hk))
  · intro c hc hn
    exact h.agents c (fun hh => hc (List.mem_append_left _ hh))
      (fun hh => hn (List.mem_append_left _ hh))
  · intro p q hpq hp' hq'
    exact h.wires p q hpq (fun c hc => hp' c (List.mem_append_left _ hc))
      (fun c hc => hq' c (List.mem_append_left _ hc))
  · exact h.interface
  · exact h.loops

/-- Freshness excludes an old external cell from the replacement support. -/
theorem LocalChange.disjoint_after {S : Signature} {N G : Net S} {bs as : List Name}
    (h : LocalChange N G bs as) {c : Name} (hp : (N.agents c).isSome) (hn : c ∉ bs) :
    c ∉ as := by
  intro hm
  rw [h.fresh c hm hn] at hp
  cases hp

/-- A live cell outside the replaced support retains its exact kind. -/
theorem LocalChange.preserve_agent {S : Signature} {N G : Net S} {bs as : List Name}
    (h : LocalChange N G bs as) {c : Name} {k : S.Kind}
    (hk : N.agents c = some k) (hn : c ∉ bs) : G.agents c = some k := by
  rw [h.agents c hn (h.disjoint_after (by rw [hk]; rfl) hn)]
  exact hk

/-- Old external wired ports also lie outside the freshly introduced support. -/
theorem LocalChange.external_owner {S : Signature} {N G : Net S} {bs as : List Name}
    (h : LocalChange N G bs as) (hw : WF N) {q : Port}
    (hq : (N.wire q).isSome) (ho : ∀ c ∈ bs, q.owner ≠ some c) :
    ∀ c ∈ as, q.owner ≠ some c := by
  intro c hc
  by_cases hb : c ∈ bs
  · exact ho c hb
  · exact owner_ne_absent hw hq (h.fresh c hc hb)

/-- Intermediate agents cancel; old external wires stay outside fresh support. -/
theorem LocalChange.trans {S : Signature} {N M G : Net S} {bs mid as : List Name}
    (h : LocalChange N M bs mid) (g : LocalChange M G mid as) (hw : WF N) :
    LocalChange N G bs as := by
  constructor
  · intro c hc hn
    by_cases hm : c ∈ mid
    · exact g.removed c hm hn
    · rw [g.agents c hm hn]
      exact h.removed c hc hm
  · exact g.present
  · intro c hc hn
    by_cases hm : c ∈ mid
    · exact h.fresh c hm hn
    · have he := g.fresh c hc hm
      rw [h.agents c hn hm] at he
      exact he
  · intro c hc hn
    by_cases hm : c ∈ mid
    · exact (g.removed c hm hn).trans (h.fresh c hm hc).symm
    · exact (g.agents c hm hn).trans (h.agents c hc hm)
  · intro p q hpq hp hq
    have away : ∀ z : Port, (N.wire z).isSome →
        (∀ c ∈ bs, z.owner ≠ some c) → ∀ c ∈ mid, z.owner ≠ some c := by
      intro z hz hz' c hc
      by_cases hb : c ∈ bs
      · exact hz' c hb
      · exact owner_ne_absent hw hz (h.fresh c hc hb)
    exact g.wires p q (h.wires p q hpq hp hq)
      (away p (by rw [hpq]; rfl) hp)
      (away q (by rw [hw.wiring.reverse hpq]; rfl) hq)
  · exact g.interface.trans h.interface
  · exact g.loops.trans h.loops

/-- Newly allocated names, for an arbitrary signature and RHS. -/
def allocated {S : Signature} (r : Rule S) (a b : Name) : List Name :=
  (List.range r.rhs.kinds.length).map (Name.made a b)

/-- A single actual firing has the expected exact local support effect. -/
theorem fire_local_change {S : Signature} {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    (hl : (fire N r a b).loops = N.loops) :
    LocalChange N (fire N r a b) [a, b] (allocated r a b) := by
  have ha := hen.active.left
  constructor
  · intro c hc _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [fire]
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [fire_agents_created, List.getElem?_eq_getElem (List.mem_range.mp hi)]
    rfl
  · intro c hc _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hw.fresh ha i
  · intro c hc hn
    have hca : c ≠ a := by intro he; exact hc (by simp [he])
    have hcb : c ≠ b := by intro he; exact hc (by simp [he])
    cases hold : N.agents c with
    | none =>
      cases hnew : (fire N r a b).agents c with
      | none => rfl
      | some k =>
        exfalso
        have hp : ((fire N r a b).agents c).isSome := by rw [hnew]; rfl
        rcases fire_present_cases hp with ⟨_, _, ho⟩ | ⟨i, rfl, hi⟩
        · rw [hold] at ho
          cases ho
        · have hlt : i < r.rhs.kinds.length := by
            by_cases hlt : i < r.rhs.kinds.length
            · exact hlt
            · rw [List.getElem?_eq_none (by omega)] at hi
              cases hi
          exact hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, rfl⟩)
    | some k =>
      rw [fire_agents_old (r := r) hw ha (by rw [hold]; rfl) hca hcb]
      exact hold
  · intro p q hpq hp hq
    apply fire_preserves_old_wire hw hr ha hpq
    · rintro (he | he)
      · exact hp a (by simp) he
      · exact hp b (by simp) he
    · rintro (he | he)
      · exact hq a (by simp) he
      · exact hq b (by simp) he
  · rfl
  · exact hl

/-- Generalize the eager boundary-to-cell surgery lemma over its signature.
The wire-composition theorem itself is reused unchanged. -/
theorem boundary_to_cell {S : Signature} {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b) {i k j : Nat} {q : Port}
    (hi : i < S.arity r.left + S.arity r.right)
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
    simp only [TC.cell_owner, Option.some.injEq, not_or]
    exact ⟨Ne.symm (Name.ne_made_left a b k), Ne.symm (Name.ne_made_right a b k)⟩
  have hjoin : (.port (r.oldAux a b i), Socket.boundary i) ∈ r.joins a b := by
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have he := TC.compose_reconnect (initialWire_valid hw hr hpa) (r.joins_linear hab)
    (initialWire_join_covered hw hr hen.left hen.right) hjoin oldWire newWire
    (r.port_not_join a b q hq) (r.port_not_join a b _ newAway)
  simp [fire, hq, he]

end TreeCalculus.Ix.Lazy
