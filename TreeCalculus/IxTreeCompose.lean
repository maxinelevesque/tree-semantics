/-
# Composing exact local replacements

**`LocalChange.trans`** composes replacements with the same intermediate
support, cancelling temporary agents. `LocalChange.congr` permits reordering
support lists without changing their meaning. **`RegionShape.local_frame`**
preserves an untouched constructor region through a complete local run.

Not proved here. These composition tools construct no copying, erasure, or
application run by themselves. They require the local replacement certificates.
-/
import TreeCalculus.IxTreeLocal

namespace TreeCalculus.Ix.TC

/-- A wired port cannot belong to an absent agent. -/
theorem owner_ne_of_absent {N : Net treeSig} (hw : WF N) {p : Port}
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

/-- Replacement supports are sets: enumeration and multiplicity are immaterial. -/
theorem LocalChange.congr {N G : Net treeSig} {bs as bs' as' : List Name}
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

/-- Intermediate support cancels, including agents created and then consumed.
Well-formedness is used only to exclude fresh names from the old external wires. -/
theorem LocalChange.trans {N M G : Net treeSig} {bs mid as : List Name}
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
      · exact owner_ne_of_absent hw hz (h.fresh c hc hb)
    exact g.wires p q (h.wires p q hpq hp hq)
      (away p (by rw [hpq]; rfl) hp)
      (away q (by rw [hw.wiring.reverse hpq]; rfl) hq)
  · exact g.interface.trans h.interface
  · exact g.loops.trans h.loops

/-- Frame a constructor region through an arbitrary certified local change. -/
theorem RegionShape.local_frame {N G : Net treeSig} {bs as ns : List Name}
    {q : Port} {t : Tree} (h : RegionShape N q t ns)
    (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs ∧ c ∉ as)
    (hq : ∀ c ∈ bs, q.owner ≠ some c) : RegionShape G q t ns := by
  induction h with
  | @leaf q c hw hk =>
    have hcn := hn c (by simp)
    refine .leaf (hc.wires _ _ hw hq ?_) ?_
    · intro b hb he
      have ec : c = b := Option.some.inj he
      exact hcn.1 (ec ▸ hb)
    · rw [hc.agents c hcn.1 hcn.2]; exact hk
  | @stem q c t ns hw hk ht ih =>
    have hcn := hn c (by simp)
    have away : ∀ b ∈ bs, (Port.principal c).owner ≠ some b := by
      intro b hb he
      have ec : c = b := Option.some.inj he
      exact hcn.1 (ec ▸ hb)
    refine .stem (hc.wires _ _ hw hq away) ?_ ?_
    · rw [hc.agents c hcn.1 hcn.2]; exact hk
    · exact ih (fun b hb => hn b (by simp [hb])) away
  | @fork q c t u ns ms hw hk ht hu iht ihu =>
    have hcn := hn c (by simp)
    have away : ∀ b ∈ bs, (Port.principal c).owner ≠ some b := by
      intro b hb he
      have ec : c = b := Option.some.inj he
      exact hcn.1 (ec ▸ hb)
    refine .fork (hc.wires _ _ hw hq away) ?_ ?_ ?_
    · rw [hc.agents c hcn.1 hcn.2]; exact hk
    · exact iht (fun b hb => hn b (by simp [hb])) away
    · exact ihu (fun b hb => hn b (by simp [hb])) away

/-- If a region is outside the consumed support, freshness excludes it from
all newly introduced support as well. -/
theorem LocalChange.disjoint_after {N G : Net treeSig} {bs as : List Name}
    (h : LocalChange N G bs as) {c : Name} (hp : (N.agents c).isSome) (hn : c ∉ bs) :
    c ∉ as := by
  intro hm
  rw [h.fresh c hm hn] at hp
  cases hp

/-- A region with disjoint support is framed by a local replacement. -/
theorem RegionShape.frame_change {N G : Net treeSig} {bs as ns : List Name}
    {q : Port} {t : Tree} (h : RegionShape N q t ns)
    (hc : LocalChange N G bs as) (hn : ∀ c ∈ ns, c ∉ bs)
    (hq : ∀ c ∈ bs, q.owner ≠ some c) : RegionShape G q t ns := by
  apply h.local_frame hc
  · intro c hm
    obtain ⟨k, hk, _⟩ := h.producers c hm
    exact ⟨hn c hm, hc.disjoint_after (by rw [hk]; rfl) (hn c hm)⟩
  · exact hq

/-- Constructor-region support excludes every present consumer. -/
theorem RegionShape.consumer_not_mem {N : Net treeSig} {q : Port} {t : Tree}
    {ns : List Name} (h : RegionShape N q t ns) {c : Name} {k : Kind}
    (hk : N.agents c = some k) (hc : consumer k = true) : c ∉ ns := by
  intro hm
  obtain ⟨j, hj, hp⟩ := h.producers c hm
  have he : k = j := Option.some.inj (hk.symm.trans hj)
  rw [he] at hc
  simp [consumer, hp] at hc

/-- Present agents outside the consumed support retain their exact kinds. -/
theorem LocalChange.preserve_agent {N G : Net treeSig} {bs as : List Name}
    (h : LocalChange N G bs as) {c : Name} {k : Kind}
    (hk : N.agents c = some k) (hn : c ∉ bs) : G.agents c = some k := by
  rw [h.agents c hn (h.disjoint_after (by rw [hk]; rfl) hn)]
  exact hk

end TreeCalculus.Ix.TC
