/-
# Constructor sites under duplicator-head substitution

**`constructor_position_sig`** proves that a constructor after head
substitution is either an old constructor at the same syntax path or a copy
of the fired head at an old occurrence of the selected duplicator output.
There are no other constructor sites: the children of a copied head are
ports. **`textKind_mapText_sig_cons`** states this classification at the
root-and-position level used by the naming relation `R`.
**`textKind_fireDup_cons`** combines it with child-root relocation to classify
constructor agents after an entire textual duplicator interaction.

Not proved here. The result classifies constructor identities but does not
choose their Ix names or prove a wire correspondence after substitution.
It does not discharge either full one-step simulation or the unconditional
exact-count transfers.
-/
import TreeCalculus.IxPolarSimRelocate

namespace TreeCalculus.Ix.Polar

private theorem port_position_kind (n : INet.Name) (i : Bool) (pos : List Bool) :
    (atPosition (.port n i) pos).bind headKind = none := by
  cases pos <;> rfl

private theorem headKind_head {t : INet.W} (ht : t.isCons = true) (n : INet.Name) (i : Bool) :
    headKind (t.head n i) = headKind t := by
  cases t <;> first | rfl | cases ht

private theorem head_child_position_kind {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (i b : Bool) (pos : List Bool) :
    (atPosition (t.head n i) (b :: pos)).bind headKind = none := by
  cases t with
  | leaf => rfl
  | stem v => cases b <;> first | exact port_position_kind _ _ pos | rfl
  | fork u v => cases b <;> exact port_position_kind _ _ pos
  | port m j => cases ht

private theorem position_kind_sig {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (pos : List Bool) (w : INet.W) :
    (atPosition (INet.sig n t w) pos).bind headKind =
      (atPosition w pos).bind (fun v => headKind (INet.sig n t v)) := by
  induction pos generalizing w with
  | nil => rfl
  | cons b bs ih =>
    cases w with
    | leaf => rfl
    | stem v =>
      cases b with
      | false => exact ih v
      | true => rfl
    | fork u v => cases b; exact ih u; exact ih v
    | port m i =>
      by_cases hm : m = n
      · subst m
        simpa only [INet.sig, INet.W.subst, ite_true, atPosition, INet.W.child,
          Option.bind_none] using head_child_position_kind ht n i b bs
      · simp [INet.sig, INet.W.subst, hm, atPosition, INet.W.child]

private theorem headKind_sig_iff {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (w : INet.W) (k : NetsKind) :
    headKind (INet.sig n t w) = some k ↔ headKind w = some k ∨
      ∃ i, w = .port n i ∧ headKind t = some k := by
  cases w with
  | leaf => simp [INet.sig, INet.W.subst, headKind]
  | stem v => simp [INet.sig, INet.W.subst, headKind]
  | fork u v => simp [INet.sig, INet.W.subst, headKind]
  | port m i =>
    by_cases hm : m = n
    · subst m
      simp only [INet.sig, INet.W.subst, ite_true, headKind_head ht]
      simp [headKind]
    · simp [INet.sig, INet.W.subst, headKind, hm]

/-- Every new constructor is either a survivor at the same position or
the copied head at an old output occurrence, with its original output index. -/
theorem constructor_position_sig {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (w : INet.W) (pos : List Bool) (k : NetsKind) :
    (∃ v, atPosition (INet.sig n t w) pos = some v ∧ headKind v = some k) ↔
      (∃ v, atPosition w pos = some v ∧ headKind v = some k) ∨
      (∃ i, atPosition w pos = some (.port n i) ∧ headKind t = some k) := by
  rw [← Option.bind_eq_some_iff, position_kind_sig ht, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hk⟩
    rcases (headKind_sig_iff ht n v k).1 hk with hkOld | ⟨i, rfl, hkCopy⟩
    · exact .inl ⟨v, hv, hkOld⟩
    · exact .inr ⟨i, hv, hkCopy⟩
  · rintro (⟨v, hv, hk⟩ | ⟨i, hi, hk⟩)
    · exact ⟨v, hv, (headKind_sig_iff ht n v k).2 (.inl hk)⟩
    · exact ⟨.port n i, hi, (headKind_sig_iff ht n (.port n i) k).2 (.inr ⟨i, rfl, hk⟩)⟩

/-- Uniform textual mapping is uniform on optional root lookup as well. -/
theorem rootWire_mapText (N : INet.Net) (f : INet.W → INet.W) (r : TextRoot) :
    rootWire (mapText N f) r = (rootWire N r).map f := by
  cases r <;> simp [rootWire, mapText, List.getElem?_map]

/-- Classify the constructor agents after head substitution in exactly the
root-and-syntax-position representation used by `R`. -/
theorem textKind_mapText_sig_cons (N : INet.Net) {t : INet.W} (ht : t.isCons = true)
    (n : INet.Name) (r : TextRoot) (pos : List Bool) (k : NetsKind) :
    TextKind (mapText N (INet.sig n t)) (.cons r pos) k ↔
      TextKind N (.cons r pos) k ∨
      ∃ i, Occurrence N r pos (.port n i) ∧ headKind t = some k := by
  constructor
  · rintro ⟨v, ⟨vroot, hr, hp⟩, hk⟩
    rw [rootWire_mapText] at hr
    obtain ⟨oldRoot, hrOld, he⟩ := Option.map_eq_some_iff.mp hr
    subst vroot
    rcases (constructor_position_sig ht n oldRoot pos k).1 ⟨v, hp, hk⟩ with
      ⟨u, hu, huk⟩ | ⟨i, hi, hik⟩
    · exact .inl ⟨u, ⟨oldRoot, hrOld, hu⟩, huk⟩
    · exact .inr ⟨i, ⟨oldRoot, hrOld, hi⟩, hik⟩
  · rintro (⟨v, ⟨oldRoot, hrOld, hp⟩, hk⟩ | ⟨i, ⟨oldRoot, hrOld, hp⟩, hk⟩)
    · obtain ⟨v', hv', hk'⟩ := (constructor_position_sig ht n oldRoot pos k).2 (.inl ⟨v, hp, hk⟩)
      exact ⟨v', ⟨INet.sig n t oldRoot, by simp [rootWire_mapText, hrOld], hv'⟩, hk'⟩
    · obtain ⟨v', hv', hk'⟩ := (constructor_position_sig ht n oldRoot pos k).2 (.inr ⟨i, hp, hk⟩)
      exact ⟨v', ⟨INet.sig n t oldRoot, by simp [rootWire_mapText, hrOld], hv'⟩, hk'⟩

/-- Exact constructor provenance after a full duplicator interaction: the
old site is obtained by root relocation; there one finds either a surviving
constructor or the output occurrence at which the head was copied. -/
theorem textKind_fireDup_cons {N : INet.Net} (hw : INet.WF N)
    {n : INet.Name} {t : INet.W} (hn : N.dup n = some t) (ht : t.isCons = true)
    (r : TextRoot) (pos : List Bool) (k : NetsKind) :
    TextKind (INet.fireDup N n t) (.cons r pos) k ↔ r ≠ .dup n ∧
      (TextKind N (.cons (childRootOrigin .dup n r pos).1
        (childRootOrigin .dup n r pos).2) k ∨
       ∃ i, Occurrence N (childRootOrigin .dup n r pos).1
         (childRootOrigin .dup n r pos).2 (.port n i) ∧ headKind t = some k) := by
  change TextKind (mapText (relocateDup N n t) (INet.sig n t)) (.cons r pos) k ↔ _
  rw [textKind_mapText_sig_cons _ ht]
  constructor
  · rintro (⟨w, ho, hk⟩ | ⟨i, ho, hk⟩)
    · obtain ⟨hr, hoOld⟩ := (occurrence_relocateDup_origin hw hn r pos w).1 ho
      exact ⟨hr, .inl ⟨w, hoOld, hk⟩⟩
    · obtain ⟨hr, hoOld⟩ := (occurrence_relocateDup_origin hw hn r pos (.port n i)).1 ho
      exact ⟨hr, .inr ⟨i, hoOld, hk⟩⟩
  · rintro ⟨hr, (⟨w, ho, hk⟩ | ⟨i, ho, hk⟩)⟩
    · exact .inl ⟨w, (occurrence_relocateDup_origin hw hn r pos w).2 ⟨hr, ho⟩, hk⟩
    · exact .inr ⟨i, (occurrence_relocateDup_origin hw hn r pos (.port n i)).2 ⟨hr, ho⟩, hk⟩

end TreeCalculus.Ix.Polar
