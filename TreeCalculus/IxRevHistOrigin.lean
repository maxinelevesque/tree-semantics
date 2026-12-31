/-
# Persistent structural labels at archive-cap ports

`Origin` recognizes an original cell port at a live archive slot or at an
ordered consumed slot of a residual. **`origin_steps`** proves that its label
at any inert attachment survives every actual history run, in arbitrary
context. **`OriginAt.iso`** transports these labels through `NetRenaming`;
neither recognition nor transport inspects canonical name ancestry.

This is a globally stated, preserved archive invariant for seam option (b).
It retains the ordered input-port labels of a compiled circuit, including
ports subsequently erased by K or leaf triage. It does not assert that an
arbitrary ordinary wire can already be reconstructed from this invariant.

Not proved here. Full ordinary/archive pairing, its preservation, and the
record-labelled loop lemma for arbitrary intermediate nets remain separate
obligations. No unlabelled predecessor uniqueness or RevTC claim is made.
-/
import TreeCalculus.IxRevHistCompileWF
import TreeCalculus.IxRevHistLocal
import TreeCalculus.IxLazyFrame

namespace TreeCalculus.Ix.Rev.Hist

/-- A record or cap cannot be consumed by a history interaction. -/
def Inert (N : Net historySig) (n : Name) : Prop :=
  (∃ t, N.agents n = some (.record t)) ∨ ∃ i, N.agents n = some (.cap i)

theorem inert_ne_live {N : Net historySig} {n a : Name} {k : TC.Kind}
    (hn : Inert N n) (ha : N.agents a = some (.live k)) : n ≠ a := by
  intro he
  subst a
  rcases hn with ⟨t, ht⟩ | ⟨i, hi⟩
  · rw [ht] at ha; cases ha
  · rw [hi] at ha; cases ha

theorem cap_step_iff {N G : Net historySig} (hw : WF N)
    (h : Step historyTable N G) (n : Name) (i : Nat) :
    G.agents n = some (.cap i) ↔ N.agents n = some (.cap i) := by
  cases h with
  | @fire r a b hr ha hb hj ho =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    constructor
    · intro hn
      rcases fire_present_cases (show ((fire N t.rule a b).agents n).isSome by
          rw [hn]; rfl) with ⟨hna, hnb, hp⟩ | ⟨k, rfl, hk⟩
      · rw [fire_agents_old hw (by rw [ha]; rfl) hp hna hnb] at hn
        exact hn
      · rw [fire_agents_created] at hn
        cases k with
        | zero => cases hn
        | succ k =>
          change (t.eager.rhs.kinds.map Kind.live)[k]? = some (.cap i) at hn
          rw [List.getElem?_map] at hn
          obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp hn
          cases hv
    · intro hn
      have hna := inert_ne_live (.inr ⟨i, hn⟩) ha
      have hnb := inert_ne_live (.inr ⟨i, hn⟩) hb
      exact (fire_agents_old hw (by rw [ha]; rfl) (by rw [hn]; rfl) hna hnb).trans hn

theorem cap_steps_iff {N G : Net historySig} {k : Nat} (hw : WF N)
    (h : Steps historyTable N k G) (n : Name) (i : Nat) :
    G.agents n = some (.cap i) ↔ N.agents n = some (.cap i) := by
  induction h with
  | refl => exact Iff.rfl
  | step hs _ ih =>
    exact (ih (hs.wf historyTable_wellFormed hw)).trans (cap_step_iff hw hs n i)

theorem inert_step {N G : Net historySig} (hw : WF N)
    (h : Step historyTable N G) {n : Name} (hn : Inert N n) : Inert G n := by
  rcases hn with ⟨t, ht⟩ | ⟨i, hi⟩
  · exact .inl ⟨t, record_persists hw h ht⟩
  · exact .inr ⟨i, (cap_step_iff hw h n i).mpr hi⟩

/-- A label uses a cell's kind and local port number, never its name. -/
inductive Origin (N : Net historySig) : Port → TC.Kind → Nat → Prop where
  | live {n k j} : N.agents n = some (.live k) → j < TC.treeSig.arity k + 1 →
      Origin N (.auxiliary n (TC.treeSig.arity k + j)) k j
  | left {n t j} : N.agents n = some (.record t) → j < t.leftArity + 1 →
      Origin N (Port.cell n j) t.eager.left j
  | right {n t j} : N.agents n = some (.record t) → j < t.rightArity + 1 →
      Origin N (Port.cell n (t.leftArity + 1 + j)) t.eager.right j

/-- A finite decoder for just the labelled archive endpoints. -/
def originLabel (N : Net historySig) : Port → Option (TC.Kind × Nat)
  | .free _ => none
  | .principal n => match N.agents n with
    | some (.record t) => some (t.eager.left, 0)
    | _ => none
  | .auxiliary n i => match N.agents n with
    | some (.live k) =>
      if TC.treeSig.arity k ≤ i ∧ i ≤ 2 * TC.treeSig.arity k then
        some (k, i - TC.treeSig.arity k) else none
    | some (.record t) =>
      if i + 1 < t.leftArity + 1 then some (t.eager.left, i + 1)
      else if i + 1 < t.oldCount then some (t.eager.right, i + 1 - (t.leftArity + 1))
      else none
    | _ => none

theorem Origin.label {N : Net historySig} {p : Port} {k : TC.Kind} {j : Nat}
    (h : Origin N p k j) : originLabel N p = some (k, j) := by
  cases h with
  | @live n k j hk hj =>
    simp [originLabel, hk,
      show TC.treeSig.arity k + j ≤ 2 * TC.treeSig.arity k by omega]
  | @left n t j hk hj =>
    cases j with
    | zero => simp [Port.cell, originLabel, hk]
    | succ j => simp [Port.cell, originLabel, hk, hj]
  | @right n t j hk hj =>
    have he : t.leftArity + 1 + j = (t.leftArity + j) + 1 := by omega
    rw [he]
    simp [Port.cell, originLabel, hk, Tag.oldCount,
      show ¬ t.leftArity + j + 1 < t.leftArity + 1 by omega,
      show t.leftArity + j + 1 < t.leftArity + t.rightArity + 2 by omega,
      show t.leftArity + j + 1 - (t.leftArity + 1) = j by omega]

theorem Origin.functional {N : Net historySig} {p : Port} {k l : TC.Kind} {i j : Nat}
    (h : Origin N p k i) (g : Origin N p l j) : k = l ∧ i = j := by
  exact Prod.mk.inj (Option.some.inj (h.label.symm.trans g.label))

theorem mapPort_cell (f : Name → Name) (n : Name) (i : Nat) :
    mapPort f (Port.cell n i) = Port.cell (f n) i := by cases i <;> rfl

theorem Origin.iso {N G : Net historySig} (e : NetRenaming N G)
    {p : Port} {k : TC.Kind} {j : Nat} (h : Origin N p k j) :
    Origin G (mapPort e.forward p) k j := by
  cases h with
  | live hk hj => exact .live ((e.kinds _ (by rw [hk]; rfl)).trans hk) hj
  | left hk hj =>
    rw [mapPort_cell]
    exact .left ((e.kinds _ (by rw [hk]; rfl)).trans hk) hj
  | right hk hj =>
    rw [mapPort_cell]
    exact .right ((e.kinds _ (by rw [hk]; rfl)).trans hk) hj

/-- The label seen across a physical archive wire. -/
def OriginAt (N : Net historySig) (p : Port) (k : TC.Kind) (j : Nat) : Prop :=
  ∃ q, N.wire p = some q ∧ Origin N q k j

theorem OriginAt.functional {N : Net historySig} {p : Port} {k l : TC.Kind} {i j : Nat}
    (h : OriginAt N p k i) (g : OriginAt N p l j) : k = l ∧ i = j := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨r, hr, hm⟩ := g
  have he := Option.some.inj (hq.symm.trans hr)
  subst r
  exact hl.functional hm

theorem OriginAt.iso {N G : Net historySig} (hw : WF N) (e : NetRenaming N G)
    {p : Port} {k : TC.Kind} {j : Nat} (h : OriginAt N p k j) :
    OriginAt G (mapPort e.forward p) k j := by
  obtain ⟨q, hq, ho⟩ := h
  refine ⟨mapPort e.forward q, ?_, ho.iso e⟩
  rw [e.wiring p ((hw.coverage p).mp (by rw [hq]; rfl)), hq]
  rfl

private theorem origin_archive_left (t : Tag) {j : Nat} (hj : j < t.leftArity + 1) :
    t.archiveBoundary j = t.leftArity + j := by simp [Tag.archiveBoundary, hj]

private theorem origin_archive_right (t : Tag) {j : Nat} :
    t.archiveBoundary (t.leftArity + 1 + j) =
      2 * t.leftArity + 1 + t.rightArity + j := by
  simp [Tag.archiveBoundary,
    show ¬ t.leftArity + 1 + j < t.leftArity + 1 by omega]

/-- A chosen cap/record port retains its input label across any actual step. -/
theorem origin_step {N G : Net historySig} (hw : WF N) (hs : Step historyTable N G)
    {n : Name} (hn : Inert N n) {p : Port} (hp : p.owner = some n)
    {k : TC.Kind} {j : Nat} (h : OriginAt N p k j) : OriginAt G p k j := by
  obtain ⟨q, hq, hlabel⟩ := h
  cases hs with
  | @fire r a b hr ha hb hj ho =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    have hpa := inert_ne_live hn ha
    have hpb := inert_ne_live hn hb
    have pAway : ¬ (p.owner = some a ∨ p.owner = some b) := by
      simpa only [hp, Option.some.injEq, not_or] using And.intro hpa hpb
    have he : Enabled N t.rule a b := ⟨ha, hb, hj, ho⟩
    have htw := historyTable_wellFormed _ t.mem_table
    have preserve {m : Name} {v : Kind} (hk : N.agents m = some v)
        (hma : m ≠ a) (hmb : m ≠ b) :
        (fire N t.rule a b).agents m = some v :=
      (fire_agents_old hw he.active.left (by rw [hk]; rfl) hma hmb).trans hk
    cases hlabel with
    | @live m k j hk hport =>
      by_cases hma : m = a
      · subst m
        have hkind : k = t.eager.left := Kind.live.inj (Option.some.inj (hk.symm.trans ha))
        subst k
        change j < t.leftArity + 1 at hport
        have hslot : j < t.oldCount := by unfold Tag.oldCount; omega
        have hbound : t.leftArity + j <
            historySig.arity t.rule.left + historySig.arity t.rule.right := by
          change _ < (2 * t.leftArity + 1) + (2 * t.rightArity + 1)
          omega
        have haux : t.rule.oldAux a b (t.leftArity + j) =
            .auxiliary a (t.leftArity + j) := by
          change (if t.leftArity + j < 2 * t.leftArity + 1 then _ else _) = _
          rw [ite_eq_left (by omega)]
        have hlink := htw.wiring.1.reverse (t.archive_wire j (List.mem_range.mpr hslot))
        rw [origin_archive_left t hport] at hlink
        refine ⟨Port.cell (.made a b 0) j, ?_, .left (fire_agents_created _ _ _ _ 0) hport⟩
        exact Lazy.boundary_to_cell hw htw he hbound
          (haux.symm ▸ hw.wiring.reverse hq) hlink pAway
      · by_cases hmb : m = b
        · subst m
          have hkind : k = t.eager.right := Kind.live.inj (Option.some.inj (hk.symm.trans hb))
          subst k
          change j < t.rightArity + 1 at hport
          have hslot : t.leftArity + 1 + j < t.oldCount := by unfold Tag.oldCount; omega
          have hbound : 2 * t.leftArity + 1 + t.rightArity + j <
              historySig.arity t.rule.left + historySig.arity t.rule.right := by
            change _ < (2 * t.leftArity + 1) + (2 * t.rightArity + 1)
            omega
          have haux : t.rule.oldAux a b (2 * t.leftArity + 1 + t.rightArity + j) =
              .auxiliary b (t.rightArity + j) := by
            change (if 2 * t.leftArity + 1 + t.rightArity + j < 2 * t.leftArity + 1 then _ else _) = _
            rw [ite_eq_right (by omega)]
            change Port.auxiliary b
              (2 * t.leftArity + 1 + t.rightArity + j - (2 * t.leftArity + 1)) = _
            congr 1
            omega
          have hlink := htw.wiring.1.reverse
            (t.archive_wire (t.leftArity + 1 + j) (List.mem_range.mpr hslot))
          rw [origin_archive_right] at hlink
          refine ⟨Port.cell (.made a b 0) (t.leftArity + 1 + j), ?_,
            .right (fire_agents_created _ _ _ _ 0) hport⟩
          exact Lazy.boundary_to_cell hw htw he hbound
            (haux.symm ▸ hw.wiring.reverse hq) hlink pAway
        · refine ⟨_, ?_, .live (preserve hk hma hmb) hport⟩
          exact fire_preserves_old_wire hw htw he.active.left hq pAway
            (by simpa [Port.owner] using And.intro hma hmb)
    | @left m u j hk hport =>
      have hma := inert_ne_live (.inl ⟨u, hk⟩) ha
      have hmb := inert_ne_live (.inl ⟨u, hk⟩) hb
      refine ⟨_, ?_, .left (preserve hk hma hmb) hport⟩
      exact fire_preserves_old_wire hw htw he.active.left hq pAway
        (by simpa [TC.cell_owner] using And.intro hma hmb)
    | @right m u j hk hport =>
      have hma := inert_ne_live (.inl ⟨u, hk⟩) ha
      have hmb := inert_ne_live (.inl ⟨u, hk⟩) hb
      refine ⟨_, ?_, .right (preserve hk hma hmb) hport⟩
      exact fire_preserves_old_wire hw htw he.active.left hq pAway
        (by simpa [TC.cell_owner] using And.intro hma hmb)

/-- **Ordered input-port labels survive arbitrary history runs.** -/
theorem origin_steps {N G : Net historySig} {l : Nat} (hw : WF N)
    (hs : Steps historyTable N l G) {n : Name} (hn : Inert N n)
    {p : Port} (hp : p.owner = some n) {k : TC.Kind} {j : Nat}
    (h : OriginAt N p k j) : OriginAt G p k j := by
  induction hs with
  | refl => exact h
  | step he _ ih =>
    exact ih (he.wf historyTable_wellFormed hw) (inert_step hw he hn)
      (origin_step hw he hn hp h)

end TreeCalculus.Ix.Rev.Hist
