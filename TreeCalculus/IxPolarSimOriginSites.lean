/-
# Inverting child-root relocation on surviving textual sites

**`occurrence_propagate_destination`** transports any old occurrence other
than the consumed head to a reduct site, preserving its exact origin.
**`childRootOrigin_ne_head`** excludes the removed constructor from every
surviving relocated site.

Not proved here. These syntax-site results do not handle output head
substitution, canonical names, or graph wiring.
-/
import TreeCalculus.IxPolarSimRelocate

namespace TreeCalculus.Ix.Polar

/-- A surviving relocated site never comes from the consumed head. -/
theorem childRootOrigin_ne_head (s : ConsumerStore) (n : INet.Name)
    (r : TextRoot) (pos : List Bool) (hr : r ≠ s.root n) :
    childRootOrigin s n r pos ≠ (s.root n, []) := by
  unfold childRootOrigin
  split
  · simp
  · split
    · simp
    · intro h
      exact hr (Prod.mk.inj h).1

/-- Any old occurrence except the consumed head has a relocated destination. -/
theorem occurrence_propagate_destination {N : INet.Net} (s : ConsumerStore)
    {n : INet.Name} {t : INet.W} (ha : INet.Anti (s.store N))
    (hn : s.store N n = some t) {r : TextRoot} {pos : List Bool} {w : INet.W}
    (ho : Occurrence N r pos w) (hne : (r, pos) ≠ (s.root n, [])) :
    ∃ r' pos', r' ≠ s.root n ∧ childRootOrigin s n r' pos' = (r, pos) ∧
      Occurrence (s.propagate N n t) r' pos' w := by
  have inj : ∀ n m, s.root n = s.root m → n = m := by
    cases s <;> intro n m h <;> exact (by simpa [ConsumerStore.root] using h)
  by_cases hr : r = s.root n
  · subst r
    cases pos with
    | nil => exact False.elim (hne rfl)
    | cons b bs =>
      have hsite : childRootOrigin s n (s.root (n ++ [b])) bs = (s.root n, b :: bs) := by
        cases b with
        | false => simp [childRootOrigin]
        | true =>
          have hft : s.root (n ++ [true]) ≠ s.root (n ++ [false]) := by
            intro h
            have h' := inj _ _ h
            simp at h'
          simp [childRootOrigin, hft]
      have hr' : s.root (n ++ [b]) ≠ s.root n := fun h => INet.child_ne_self n b (inj _ _ h)
      refine ⟨s.root (n ++ [b]), bs, hr', hsite, ?_⟩
      apply (occurrence_propagate_origin s ha hn _ _ _).2
      exact ⟨hr', by simpa [hsite] using ho⟩
  · have hchild : ∀ b, r ≠ s.root (n ++ [b]) := by
      intro b he
      obtain ⟨v, hv, _⟩ := ho
      subst r
      have hroot : s.store N (n ++ [b]) = some v := by
        cases s <;> exact hv
      have fresh := ha.below_none (show (s.store N n).isSome from by simp [hn])
      rw [fresh _ (INet.below_child n b)] at hroot
      cases hroot
    have hsite : childRootOrigin s n r pos = (r, pos) := by
      simp [childRootOrigin, hchild]
    exact ⟨r, pos, hr, hsite,
      (occurrence_propagate_origin s ha hn r pos w).2 ⟨hr, by simpa [hsite] using ho⟩⟩

end TreeCalculus.Ix.Polar
