/-
# Framing constructor regions in arbitrary signatures

**`RegionShape.frame`** preserves a region through an unrelated firing;
**`RegionShape.reconnect_frame`** moves its root along a boundary-to-cell
link while retaining its entire interior. **`RegionShape.frame_change`**
frames through an exact local replacement. The `LocalChange` abbreviation
reuses A1's signature-independent certificate and its composition theorem.
**`output_of_replacement`** turns exhaustive initial support into an exact
output with no leftover agent or scalar loop.

Not proved here. These frame lemmas construct no evaluation or resource run.
Loop preservation is part of `LocalChange`, not a consequence of framing.
-/
import TreeCalculus.IxRegion
import TreeCalculus.IxLazySurgery

namespace TreeCalculus.Ix.Region

/-- A1's exact support, wire, interface and loop replacement certificate. -/
abbrev LocalChange := @Lazy.LocalChange

variable {S : Signature} {C : Constructors S}

/-- Transport only the agents and forward wires actually inspected by a region. -/
theorem RegionShape.transport {N G : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns)
    (ha : ∀ c ∈ ns, G.agents c = N.agents c)
    (hw : ∀ p c, N.wire p = some (.principal c) → c ∈ ns →
      (p = q ∨ ∃ d ∈ ns, p.owner = some d) → G.wire p = some (.principal c)) :
    RegionShape C G q t ns := by
  induction h with
  | @leaf q c hop hk =>
    exact .leaf (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk)
  | @stem q c t cs hop hk ht ih =>
    refine .stem (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk) ?_
    apply ih (fun d hd => ha d (by simp [hd]))
    intro p d hp hd hown
    apply hw p d hp (by simp [hd])
    rcases hown with rfl | ⟨e, he, ho⟩
    · exact .inr ⟨c, by simp, rfl⟩
    · exact .inr ⟨e, by simp [he], ho⟩
  | @fork q c t u cs ds hop hk ht hu iht ihu =>
    refine .fork (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk) ?_ ?_
    · apply iht (fun d hd => ha d (by simp [hd]))
      intro p d hp hd hown
      apply hw p d hp (by simp [hd])
      rcases hown with rfl | ⟨e, he, ho⟩
      · exact .inr ⟨c, by simp, rfl⟩
      · exact .inr ⟨e, by simp [he], ho⟩
    · apply ihu (fun d hd => ha d (by simp [hd]))
      intro p d hp hd hown
      apply hw p d hp (by simp [hd])
      rcases hown with rfl | ⟨e, he, ho⟩
      · exact .inr ⟨c, by simp, rfl⟩
      · exact .inr ⟨e, by simp [he], ho⟩

/-- Firing outside the region's support and attachment preserves its shape. -/
theorem RegionShape.frame {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) (hwf : WF N) {r : Rule S} (hr : r.WellFormed)
    {a b : Name} (ha : (N.agents a).isSome)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    RegionShape C (fire N r a b) q t ns := by
  apply h.transport
  · intro c hc
    exact fire_agents_old hwf ha (h.present hc) (hn c hc).1 (hn c hc).2
  · intro p c hp hc hown
    apply fire_preserves_old_wire hwf hr ha hp
    · rcases hown with rfl | ⟨d, hd, ho⟩
      · exact hq
      · simpa only [ho, Option.some.injEq, not_or] using hn d hd
    · simpa only [Port.owner, Option.some.injEq, not_or] using hn c hc

/-- An unrelated firing may change the attachment while retaining the interior. -/
theorem RegionShape.frame_retarget {N : Net S} {q q' : Port} {t : Tree}
    {ns : List Name} (h : RegionShape C N q t ns) (hwf : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hroot : ∀ c, N.wire q = some (.principal c) →
      (fire N r a b).wire q' = some (.principal c)) :
    RegionShape C (fire N r a b) q' t ns := by
  cases h with
  | @leaf q c hw hk =>
    have hc := hn c (by simp)
    refine .leaf (hroot c hw) ?_
    rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
    exact hk
  | @stem q c t cs hw hk ht =>
    have hc := hn c (by simp)
    refine .stem (hroot c hw) ?_ ?_
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ht.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)
  | @fork q c t u cs ds hw hk ht hu =>
    have hc := hn c (by simp)
    refine .fork (hroot c hw) ?_ ?_ ?_
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ht.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)
    · exact hu.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)

/-- Arbitrary table rules may reconnect a constructor region through an RHS cell. -/
theorem RegionShape.reconnect_frame {N : Net S} (hw : WF N) {r : Rule S}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    {t : Tree} {ns : List Name} {i k j : Nat}
    (h : RegionShape C N (r.oldAux a b i) t ns)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hi : i < S.arity r.left + S.arity r.right)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.cell k j)) :
    RegionShape C (fire N r a b) (Port.cell (.made a b k) j) t ns := by
  have hfw := fire_wf hw hr hen.left hen.right hen.joined
  apply h.frame_retarget hw hr hen.active.left hn
  intro c hc
  have hca := hn c (h.root_mem hc)
  have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
    simpa only [Port.owner, Option.some.injEq, not_or] using hca
  exact hfw.wiring.reverse (Lazy.boundary_to_cell hw hr hen hi hc hlink cAway)

/-- An exact local replacement frames any disjoint region. -/
theorem RegionShape.frame_change {N G : Net S} {q : Port} {t : Tree}
    {ns bs as : List Name} (h : RegionShape C N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) :
    RegionShape C G q t ns := by
  apply h.transport
  · intro c hm
    exact hc.agents c (hn c hm) (hc.disjoint_after (h.present hm) (hn c hm))
  · intro p c hp hm hown
    apply hc.wires p (.principal c) hp
    · rcases hown with rfl | ⟨d, hd, ho⟩
      · exact hq
      · intro e he heq
        rw [ho] at heq
        exact hn d hd ((Option.some.inj heq).symm ▸ he)
    · intro e he heq
      exact hn c hm ((Option.some.inj heq).symm ▸ he)

/-- Framing preserves distinct support and the external attachment. -/
theorem Region.frame_change {N G : Net S} {q : Port} {t : Tree}
    {ns bs as : List Name} (h : Region C N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) : Region C G q t ns :=
  ⟨h.shape.frame_change hc hn hq, h.distinct, h.external⟩

/-- A complete constructor output: exactly its agents, one result port, no loops. -/
def Output (C : Constructors S) (N : Net S) (v : Tree) : Prop :=
  ∃ ns, Region C N (.free 0) v ns ∧
    (∀ a, (N.agents a).isSome ↔ a ∈ ns) ∧ N.interface = 1 ∧ N.loops = 0

/-- Exhaustive initial support and an exact replacement exclude all garbage. -/
theorem output_of_replacement {N G : Net S} {before after : List Name} {v : Tree}
    (hs : ∀ a, (N.agents a).isSome ↔ a ∈ before)
    (hr : Region C G (.free 0) v after) (hc : LocalChange N G before after)
    (hi : N.interface = 1) (hl : N.loops = 0) : Output C G v := by
  refine ⟨after, hr, ?_, hc.interface.trans hi, hc.loops.trans hl⟩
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

/-- Constructor outputs are normal when no rule consumes a constructor on its left. -/
theorem Output.normal {T : Table S} {N : Net S} {v : Tree} (h : Output C N v)
    (ht : ∀ r ∈ T, r.left ≠ C.leaf ∧ r.left ≠ C.stem ∧ r.left ≠ C.fork) :
    Normal T N := by
  obtain ⟨ns, hr, hs, _, _⟩ := h
  intro M hm
  cases hm with
  | @fire r a b hm ha hb hj ho =>
    obtain ⟨k, hk, hp⟩ := hr.shape.kinds a ((hs a).mp (by rw [ha]; rfl))
    have he : r.left = k := Option.some.inj (ha.symm.trans hk)
    rcases hp with hp | hp | hp
    · exact (ht r hm).1 (he.trans hp)
    · exact (ht r hm).2.1 (he.trans hp)
    · exact (ht r hm).2.2 (he.trans hp)

end TreeCalculus.Ix.Region
