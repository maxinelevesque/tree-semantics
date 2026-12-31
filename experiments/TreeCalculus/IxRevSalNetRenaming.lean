/-
# The obstruction also permits renaming free labels

**`FreeEquivalent`** permits arbitrary bijective wire renaming, equation
permutation and bidirectional indirection; it relaxes W3's fixed-free-name
alpha convention. **`FreeStep`** is interaction between representatives
of these classes. **`Overlap.free_renaming_obstruction`** checks that the
new example still has distinct arms and no common predecessor with this
larger equivalence. The proof again uses presence of agent kinds, whose
invariance does not require a name map to fix any labels.

Not proved here. A general port-graph equivalence, or a theorem under a
stronger graphical no-overlap premise, is not established. This module
only checks robustness of the specified literal-contribution reading of
[Sal18], arXiv:1806.07275v4, against the free-label convention.
-/
import TreeCalculus.IxRevSalNetObstruction

namespace TreeCalculus.Ix.Rev.Sal.Net

/-- The larger equivalence allowing even once-occurring labels to move. -/
inductive FreeEquivalent : Configuration S → Configuration S → Prop where
  | refl (c) : FreeEquivalent c c
  | equiv {c d} : c.Equiv d → FreeEquivalent c d
  | rename (c : Configuration S) (π : NamePermutation) :
      FreeEquivalent c (c.rename π.toFun)
  | indirection {c d} : Indirection c d → FreeEquivalent c d
  | symm {c d} : FreeEquivalent c d → FreeEquivalent d c
  | trans {c d e} : FreeEquivalent c d → FreeEquivalent d e → FreeEquivalent c e

/-- The new convention includes W3 alpha and the original wire equivalence. -/
theorem Equivalent.free {c d : Configuration S} (h : Equivalent c d) : FreeEquivalent c d := by
  induction h with
  | refl => exact .refl _
  | alpha h =>
    obtain ⟨π, _, he⟩ := h
    exact .trans (.rename _ π) (.equiv he)
  | indirection h => exact .indirection h
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Relaxing the free-name convention still cannot create or delete agents. -/
theorem FreeEquivalent.avoids {c d : Configuration S} (h : FreeEquivalent c d)
    (k : S.Kind) : Avoids k c ↔ Avoids k d := by
  induction h with
  | refl => exact Iff.rfl
  | equiv h => exact avoids_equiv k h
  | rename c π => exact (avoids_rename k π.toFun c).symm
  | indirection h => exact avoids_indirection k h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One interaction on the larger equivalence classes, written using representatives. -/
def FreeStep (T : List (Rule S)) (c d : Configuration S) : Prop :=
  ∃ a b, FreeEquivalent c a ∧ Interaction T a b ∧ FreeEquivalent b d

/-- The displayed endpoints of a free-class step can be replaced independently. -/
theorem FreeStep.congr {T : List (Rule S)} {c c' d d' : Configuration S}
    (hc : FreeEquivalent c c') (hd : FreeEquivalent d d') :
    FreeStep T c d ↔ FreeStep T c' d' := by
  constructor
  · rintro ⟨a, b, ha, hi, hb⟩
    exact ⟨a, b, .trans (.symm hc) ha, hi, .trans hb hd⟩
  · rintro ⟨a, b, ha, hi, hb⟩
    exact ⟨a, b, .trans hc ha, hi, .trans hb (.symm hd)⟩

theorem freeStep_of_plus {T : List (Rule S)} {c d : Configuration S}
    (h : Repair.InteractionPlus T c d) : FreeStep T c d := by
  obtain ⟨b, n, hi, hs⟩ := h
  exact ⟨c, b, .refl c, hi, (Equivalent.of_run hs).free⟩

namespace Overlap

/-- The same distinct peak has no common predecessor even when free
labels may be renamed and arbitrary wire subdivisions inserted. -/
theorem free_renaming_obstruction :
    ¬ FreeEquivalent sourceR sourceS ∧
    FreeStep table sourceR target ∧ FreeStep table sourceS target ∧
    ¬ ∃ p, FreeStep table p sourceR ∧ FreeStep table p sourceS := by
  obtain ⟨hr, hs⟩ := sources_differ_on_a
  refine ⟨fun h => hr ((h.avoids Kind.a).mpr hs), freeStep_of_plus plus_peak.1,
    freeStep_of_plus plus_peak.2, ?_⟩
  rintro ⟨p, ⟨a, b, _, hi, he⟩, _⟩
  exact produces_interaction produces_f hi ((he.avoids Kind.f).mpr sources_avoid_f.1)

end Overlap
end TreeCalculus.Ix.Rev.Sal.Net
