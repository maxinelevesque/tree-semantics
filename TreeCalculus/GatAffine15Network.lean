/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# Interpretation of the actual paid network extraction

This imports the actual extraction, not a locally stipulated stand-in for it.
The two prerequisite draft blobs are copied byte-for-byte from the item-2
checkout; their hashes and uncompiled status are recorded in the n2 handoff.
Every theorem below is therefore pending remote elaboration together with
those immutable prerequisites. The native affine core imports neither them
nor the external communication library.

The input `lastFlip` selects the actual executable closing test. Its offset is
(false,false,lastFlip), not (true,true,true). An arbitrary accepted paid profile
is compatible with exactly that offset, and zero class is equivalent to the
existence of an actual paid profile. Changing the executable test changes the
class assigned by this interpretation.

Not proved here. No new operational cost, distribution/accessibility theorem,
capability payment, or external communication adapter is supplied. The paid execution allowance
is exactly the extraction's `r15NetTestBudget`.
-/
import TreeCalculus.GatAffine15Examples
import TreeCalculus.GatNetwork15Extraction

namespace TreeCalculus
namespace Gat

def r15AffineNetworkOffset (lastFlip : Bool) : r15AffineOffset 3 :=
  r15AffineTriple false false lastFlip

def r15AffineNetworkAssignment (x : r15NetProfile) : r15AffineAssignment 3 :=
  r15AffineTriple x.1 x.2.1 x.2.2

def r15AffineNetworkProfile (x : r15AffineAssignment 3) : r15NetProfile :=
  (x 0, x 1, x 2)

theorem r15AffineNetworkAssignment_profile (x : r15AffineAssignment 3) :
    r15AffineNetworkAssignment (r15AffineNetworkProfile x) = x :=
  r15AffineTriple_eta x

theorem r15AffineNetworkProfile_assignment (x : r15NetProfile) :
    r15AffineNetworkProfile (r15AffineNetworkAssignment x) = x := by
  obtain ⟨a, b, c⟩ := x
  rfl

theorem r15AffineNetworkRelation (flip a b : Bool) :
    r15NetRelation flip a b ↔ r15AffineXor a b = flip := by
  unfold r15NetRelation
  cases flip <;> cases a <;> cases b <;> decide

/-- The input data and the operationally extracted task are interpreted together. -/
theorem r15AffineNetworkTask_iff (lastFlip : Bool) (x : r15NetProfile) :
    r15NetTask lastFlip x ↔
      r15AffineCompatible r15AffineTriangle (r15AffineNetworkOffset lastFlip)
        (r15AffineNetworkAssignment x) := by
  rw [r15AffineTriangleCompatible_iff]
  unfold r15NetTask r15NetRelation
  obtain ⟨a, b, c⟩ := x
  cases lastFlip <;> cases a <;> cases b <;> cases c <;>
    decide

/-- The source is the real finite, funded tree execution extraction. -/
theorem r15AffineNetworkExtract_iff (lastFlip : Bool) (x : r15NetProfile) :
    r15NetExtract lastFlip x ↔
      r15AffineCompatible r15AffineTriangle (r15AffineNetworkOffset lastFlip)
        (r15AffineNetworkAssignment x) := by
  rw [r15NetExtract_iff, r15AffineNetworkTask_iff]

theorem r15AffineNetworkExists_iff (lastFlip : Bool) :
    (∃ x, r15NetExtract lastFlip x) ↔
      ∃ x, r15AffineCompatible r15AffineTriangle (r15AffineNetworkOffset lastFlip) x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (r15AffineNetworkExtract_iff lastFlip x).1 hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨r15AffineNetworkProfile x, (r15AffineNetworkExtract_iff _ _).2 ?_⟩
    rw [r15AffineNetworkAssignment_profile]
    exact hx

/-- Exact zero-class/paid-realizability correspondence for this actual fixture. -/
theorem r15AffineNetworkClass_zero_iff (lastFlip : Bool) :
    r15AffineClass r15AffineTriangle (r15AffineNetworkOffset lastFlip) =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ↔
        ∃ x, r15NetExtract lastFlip x := by
  rw [r15AffineClass_zero_iff, r15AffineNetworkExists_iff]

/-- A successful affine solver returns an actual funded network profile. -/
theorem r15AffineNetworkSolve_sound (lastFlip : Bool) (x : r15AffineAssignment 3)
    (hx : r15AffineSolve r15AffineTriangle (r15AffineNetworkOffset lastFlip) = some x) :
    r15NetExtract lastFlip (r15AffineNetworkProfile x) := by
  apply (r15AffineNetworkExtract_iff _ _).2
  rw [r15AffineNetworkAssignment_profile]
  exact r15AffineSolve_sound _ _ _ hx

theorem r15AffineNetwork_positive (seed : Bool) :
    r15NetExtract false (seed, seed, seed) ∧
      r15AffineClass r15AffineTriangle (r15AffineNetworkOffset false) =
        r15AffineClass r15AffineTriangle (r15AffineZero 3) := by
  have h := (r15NetSchedule_realizes seed).2
  exact ⟨h, (r15AffineNetworkClass_zero_iff false).2 ⟨_, h⟩⟩

theorem r15AffineNetwork_negative :
    r15AffineClass r15AffineTriangle (r15AffineNetworkOffset true) ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) := by
  intro h
  exact r15NetNegative ((r15AffineNetworkClass_zero_iff true).1 h)

/-- Altering the actual closing test changes zero-class to nonzero-class. -/
theorem r15AffineNetwork_changed_test :
    r15NetExtract false (false, false, false) ∧
      ¬ r15NetExtract true (false, false, false) ∧
      r15AffineClass r15AffineTriangle (r15AffineNetworkOffset false) ≠
        r15AffineClass r15AffineTriangle (r15AffineNetworkOffset true) := by
  refine ⟨(r15AffineNetwork_positive false).1, ?_, ?_⟩
  · intro h
    exact r15NetNegative ⟨_, h⟩
  · intro h
    apply r15AffineNetwork_negative
    rw [← h]
    exact (r15AffineNetwork_positive false).2

end Gat
end TreeCalculus
