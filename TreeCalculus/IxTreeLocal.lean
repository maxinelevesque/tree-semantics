/-
# Exact local effects of one firing

**`fire_localChange`** packages the pointwise firing invariants as a
`LocalChange` certificate: only the consumed pair is removed and exactly the
indexed RHS names are inserted. A loop-preservation equation remains an
explicit premise. **`owner_not_created`** says a previously wired port cannot
be owned by a future creation of a present pair.

Not proved here. This single-step replacement is not a compositional
multi-step copy, erase, or application simulation.
-/
import TreeCalculus.IxTreeSound
import TreeCalculus.IxTreeLoops

namespace TreeCalculus.Ix.TC

/-- All canonical names allocated by a rule body. -/
def createdNames (r : Rule treeSig) (a b : Name) : List Name :=
  (List.range r.rhs.kinds.length).map (Name.made a b)

theorem rhs_present_lt {r : Rule treeSig} {k : Nat} (hk : (r.rhs.kinds[k]?).isSome) :
    k < r.rhs.kinds.length := by
  by_cases hl : k < r.rhs.kinds.length
  · exact hl
  · rw [List.getElem?_eq_none (by omega)] at hk
    cases hk

/-- Every actual single firing has the stated exact local effect, provided
its independently computed scalar loop count is unchanged. -/
theorem fire_localChange {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    (hloops : (fire N r a b).loops = N.loops) :
    LocalChange N (fire N r a b) [a, b] (createdNames r a b) := by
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
        · exact hn (List.mem_map.mpr ⟨i, List.mem_range.mpr (rhs_present_lt hi), rfl⟩)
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
  · exact hloops

/-- A covered old port is never owned by a future creation of a present pair. -/
theorem owner_not_created {N : Net treeSig} (hw : WF N) {a b : Name}
    (ha : (N.agents a).isSome) {p : Port} (hp : (N.wire p).isSome) (k : Nat) :
    p.owner ≠ some (.made a b k) := by
  intro ho
  have hc := (hw.coverage p).mp hp
  cases p with
  | free i => cases ho
  | principal n =>
    have he : n = .made a b k := Option.some.inj ho
    subst n
    change (N.agents (.made a b k)).isSome at hc
    rw [hw.fresh ha k] at hc
    cases hc
  | auxiliary n j =>
    have he : n = .made a b k := Option.some.inj ho
    subst n
    obtain ⟨c, hc, _⟩ := hc
    rw [hw.fresh ha k] at hc
    cases hc

/-- Extend a local replacement by explicitly retained, present cells. -/
theorem LocalChange.keep {N G : Net treeSig} {before after kept : List Name}
    (h : LocalChange N G before after) (hp : ∀ c ∈ kept, (G.agents c).isSome) :
    LocalChange N G (before ++ kept) (after ++ kept) := by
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

/-- Every name in a constructor region is present, hence cannot be a fresh
creation of a currently present pair. -/
theorem RegionShape.fresh_not_mem {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) (hw : WF N) {a b : Name} (ha : (N.agents a).isSome)
    (k : Nat) : .made a b k ∉ ns := by
  intro hm
  obtain ⟨c, hc, _⟩ := h.producers _ hm
  rw [hw.fresh ha k] at hc
  cases hc

/-- An exact local replacement in a graph containing only its initial region
produces a complete no-garbage output when the result attachment is free zero. -/
theorem output_of_exact_replacement {N G : Net treeSig} {before after : List Name} {v : Tree}
    (hs : ∀ a, (N.agents a).isSome ↔ a ∈ before)
    (hr : Region G (.free 0) v after) (hc : LocalChange N G before after)
    (hl : N.loops = 0) : Output G v := by
  refine ⟨after, hr, ?_, hc.loops.trans hl⟩
  intro a
  constructor
  · intro ha
    by_cases hn : a ∈ after
    · exact hn
    · exfalso
      by_cases hb : a ∈ before
      · rw [hc.removed a hb hn] at ha
        cases ha
      · rw [hc.agents a hb hn] at ha
        exact hb ((hs a).mp ha)
  · exact hc.present a

/-- Transport a child constructor region through a boundary-to-cell RHS link.
The new attachment may be a principal or an auxiliary slot. -/
theorem RegionShape.reconnect_frame {N : Net treeSig} (hw : WF N) {r : Rule treeSig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    {t : Tree} {ns : List Name} {i k j : Nat}
    (h : RegionShape N (r.oldAux a b i) t ns)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hi : i < treeSig.arity r.left + treeSig.arity r.right)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.cell k j)) :
    RegionShape (fire N r a b) (Port.cell (.made a b k) j) t ns := by
  have hfw := fire_wf hw hr hen.left hen.right hen.joined
  apply h.frame_retarget hw hr hen.active.left hn
  intro c hc
  have hca := hn c (h.root_mem hc)
  have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
    simpa [Port.owner, not_or] using hca
  exact hfw.wiring.reverse (fire_boundary_to_cell hw hr hen hi hc hlink cAway)

end TreeCalculus.Ix.TC
