/-
# Free-interface single-pair sources

`openPair r p` connects each auxiliary slot of a single active pair to a
distinct free port, using a finite permutation p. **`openPair_wf`** and
**`openPair_singleRedex`** provide well-formed sources with exactly one
unordered active pair, independently of the rule body's internal redexes.

Not proved here. Firing normalization and body-clash realization are in
`IxRevOpenFire` and `IxRevBodyRealize`, respectively.
-/
import TreeCalculus.IxRevPerm
import TreeCalculus.IxRevSemantic
import TreeCalculus.IxRevCable

namespace TreeCalculus.Ix.Rev

/-- A free-port framing of the pair's complete auxiliary placement. -/
def openPair {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r)) : Net S where
  agents := fun n => if n = .base 0 then some r.left else
    if n = .base 1 then some r.right else none
  wire := fun q => match q with
    | .principal n => if n = .base 0 then some (.principal (.base 1)) else
      if n = .base 1 then some (.principal (.base 0)) else none
    | .auxiliary n i =>
      if n = .base 0 ∧ i < S.arity r.left then some (.free (p.forward i)) else
      if n = .base 1 ∧ i < S.arity r.right then
        some (.free (p.forward (S.arity r.left + i))) else none
    | .free i => if i < boundarySize r then
      some (r.oldAux (.base 0) (.base 1) (p.backward i)) else none
  interface := boundarySize r
  loops := 0

theorem openPair_oldAux {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r))
    {i : Nat} (hi : i < boundarySize r) :
    (openPair r p).wire (r.oldAux (.base 0) (.base 1) i) = some (.free (p.forward i)) := by
  unfold Rule.oldAux
  by_cases h : i < S.arity r.left
  · simp [openPair, h]
  · have hright : i - S.arity r.left < S.arity r.right := by unfold boundarySize at hi; omega
    have he : S.arity r.left + (i - S.arity r.left) = i := by omega
    simp [openPair, h, hright, he]

theorem openPair_present {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r)) (n : Name) :
    ((openPair r p).agents n).isSome ↔ n = .base 0 ∨ n = .base 1 := by
  by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
    simp [openPair, h0, h1] <;> rfl

/-- Every boundary permutation gives a finite linear well-formed source. -/
theorem openPair_wf {S : Signature} (r : Rule S) (p : FinitePerm (boundarySize r)) :
    WF (openPair r p) := by
  constructor
  · exact ⟨[.base 0, .base 1], fun n => by simpa using openPair_present r p n⟩
  · constructor
    · intro q t hqt
      cases q with
      | principal n =>
        by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
          simp [openPair, h0, h1] at hqt <;> subst t <;> simp_all [openPair]
      | auxiliary n i =>
        simp only [openPair] at hqt
        split at hqt <;> rename_i h0
        · obtain ⟨rfl, hi⟩ := h0
          cases hqt
          have bound : i < boundarySize r := by unfold boundarySize; omega
          simp [openPair, p.forward_lt i bound, p.left_inv, Rule.oldAux, hi]
        · split at hqt <;> rename_i h1
          · obtain ⟨rfl, hi⟩ := h1
            cases hqt
            have bound : S.arity r.left + i < boundarySize r := by unfold boundarySize; omega
            have hnot : ¬ S.arity r.left + i < S.arity r.left := by omega
            simp [openPair, p.forward_lt _ bound, p.left_inv, Rule.oldAux, hnot]
          · cases hqt
      | free i =>
        simp only [openPair] at hqt
        split at hqt <;> rename_i hi
        · cases hqt
          simpa only [p.right_inv] using openPair_oldAux r p (p.backward_lt i hi)
        · cases hqt
    · intro q hq
      cases q with
      | principal n =>
        by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
          simp [openPair, h0, h1] at hq <;> simp_all
      | auxiliary n i =>
        simp only [openPair] at hq
        split at hq <;> (try split at hq) <;> simp_all
      | free i =>
        simp only [openPair] at hq
        split at hq
        · simp only [Rule.oldAux] at hq
          split at hq <;> simp_all
        · cases hq
  · intro q
    cases q with
    | principal n =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [openPair, HasPort, h0, h1] <;> rfl
    | auxiliary n i =>
      by_cases h0 : n = .base 0 <;> by_cases h1 : n = .base 1 <;>
        simp [openPair, HasPort, h0, h1]
    | free i => simp [openPair, HasPort]
  · intro a b ha hb hab
    rcases (openPair_present r p a).mp ha with rfl | rfl <;>
      rcases (openPair_present r p b).mp hb with rfl | rfl <;> simp_all [Name.ancestors]

/-- These free sources contain precisely the intended unordered active pair. -/
theorem openPair_singleRedex {S : Signature} {T : Table S} (r : Rule S)
    (p : FinitePerm (boundarySize r)) (hr : r ∈ T) :
    SingleRedex T r (openPair r p) (.base 0) (.base 1) := by
  refine ⟨hr, by simp [openPair], by simp [openPair], by simp [openPair], .inr (by decide), ?_⟩
  intro a b h
  have ne := h.ne (openPair_wf r p).wiring
  rcases (openPair_present r p a).mp h.left with rfl | rfl <;>
    rcases (openPair_present r p b).mp h.right with rfl | rfl <;> simp_all

end TreeCalculus.Ix.Rev
