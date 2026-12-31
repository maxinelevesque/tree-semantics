/-
# All syntax sites introduced by duplicator-head substitution

**`position_sig_origin`** classifies every post-substitution occurrence as
an old subtree at the same path or an immediate child port of an inserted
head. **`occurrence_fireDup_cases`** lifts this classification to all textual
roots after relocation, retaining the pre-substitution occurrence.

Not proved here. The classification alone gives neither port correspondence
nor a graph simulation.
-/
import TreeCalculus.IxPolarSimCopyCoverage

namespace TreeCalculus.Ix.Polar

private theorem position_head_child {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (i b : Bool) (bs : List Bool) (v : INet.W)
    (hp : atPosition (t.head n i) (b :: bs) = some v) :
    bs = [] ∧ (t.child b).isSome ∧ v = .port (n ++ [b]) i := by
  cases t <;> cases b <;> cases bs <;>
    simp_all [INet.W.isCons, INet.W.head, atPosition, INet.W.child]

/-- Every occurrence is an old subtree image or a child port of an inserted head. -/
theorem position_sig_origin {t : INet.W} (ht : t.isCons = true) (n : INet.Name)
    (w : INet.W) (pos : List Bool) (v : INet.W)
    (hp : atPosition (INet.sig n t w) pos = some v) :
    (∃ u, atPosition w pos = some u ∧ INet.sig n t u = v) ∨
      ∃ pre i b, pos = pre ++ [b] ∧ atPosition w pre = some (.port n i) ∧
        (t.child b).isSome ∧ v = .port (n ++ [b]) i := by
  induction w generalizing pos with
  | leaf =>
    cases pos with
    | nil => exact .inl ⟨.leaf, rfl, Option.some.inj hp⟩
    | cons b bs => cases b <;> simp [INet.sig, INet.W.subst, atPosition, INet.W.child] at hp
  | stem u ih =>
    cases pos with
    | nil => exact .inl ⟨.stem u, rfl, Option.some.inj hp⟩
    | cons b bs =>
      cases b with
      | true => simp [INet.sig, INet.W.subst, atPosition, INet.W.child] at hp
      | false =>
        rcases ih bs hp with ⟨x, hx, he⟩ | ⟨pre, i, b, hpos, hpre, hb, he⟩
        · exact .inl ⟨x, hx, he⟩
        · exact .inr ⟨false :: pre, i, b, by simp [hpos], hpre, hb, he⟩
  | fork u w ihu ihw =>
    cases pos with
    | nil => exact .inl ⟨.fork u w, rfl, Option.some.inj hp⟩
    | cons b bs =>
      cases b with
      | false =>
        rcases ihu bs hp with ⟨x, hx, he⟩ | ⟨pre, i, b, hpos, hpre, hb, he⟩
        · exact .inl ⟨x, hx, he⟩
        · exact .inr ⟨false :: pre, i, b, by simp [hpos], hpre, hb, he⟩
      | true =>
        rcases ihw bs hp with ⟨x, hx, he⟩ | ⟨pre, i, b, hpos, hpre, hb, he⟩
        · exact .inl ⟨x, hx, he⟩
        · exact .inr ⟨true :: pre, i, b, by simp [hpos], hpre, hb, he⟩
  | port m i =>
    cases pos with
    | nil => exact .inl ⟨.port m i, rfl, Option.some.inj hp⟩
    | cons b bs =>
      by_cases hm : m = n
      · subst m
        have hp' : atPosition (t.head n i) (b :: bs) = some v := by
          simpa [INet.sig, INet.W.subst] using hp
        obtain ⟨rfl, hb, he⟩ := position_head_child ht n i b bs v hp'
        exact .inr ⟨[], i, b, rfl, rfl, hb, he⟩
      · simp [INet.sig, INet.W.subst, hm, atPosition, INet.W.child] at hp

/-- Classify every full copy reduct occurrence, retaining its relocated old source. -/
theorem occurrence_fireDup_cases {N : INet.Net} {n : INet.Name} {t : INet.W}
    (ht : t.isCons = true) {r : TextRoot} {pos : List Bool} {v : INet.W}
    (ho : Occurrence (INet.fireDup N n t) r pos v) :
    (∃ w, Occurrence (relocateDup N n t) r pos w ∧ INet.sig n t w = v) ∨
      ∃ pre i b, pos = pre ++ [b] ∧ Occurrence (relocateDup N n t) r pre (.port n i) ∧
        (t.child b).isSome ∧ v = .port (n ++ [b]) i := by
  obtain ⟨w, hw, hp⟩ := ho
  change rootWire (mapText (relocateDup N n t) (INet.sig n t)) r = some w at hw
  rw [rootWire_mapText] at hw
  obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hw
  rcases position_sig_origin ht n old pos v hp with ⟨u, hu, he⟩ | ⟨pre, i, b, he, hp, hb, hv⟩
  · exact .inl ⟨u, ⟨old, hold, hu⟩, he⟩
  · exact .inr ⟨pre, i, b, he, ⟨old, hold, hp⟩, hb, hv⟩

end TreeCalculus.Ix.Polar
