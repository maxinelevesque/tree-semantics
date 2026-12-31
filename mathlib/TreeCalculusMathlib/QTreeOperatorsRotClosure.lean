/-
# Second-slot projection laws and the actual rot meeting restriction

**`qto14Second_biDefinite`** transports both projection laws to fork states
while retaining their first component. **`qto14Partial_projection_pullback`**
computes a basis projection's pullback through a partial basis bijection.
**`qto14Rot_biDefinite`** applies the two-sided seq criterion to the actual
rot rearrangement: entry is its calculated basis pullback, while exit must
transport the rearrangement's image projection to the displayed final basis
subset. This is an explicit restriction on the arm, not an assumed Gram
identity for the target rot composite.

Not proved here. Arbitrary quantum arms can send the paired subspace into
superpositions whose pullback is not a basis subspace; rot closure without
the displayed exit restriction is not asserted.
-/
import TreeCalculusMathlib.QTreeOperatorsClosure

namespace TreeCalculus
namespace Gat

open Tree

theorem qto14Second_mapFork (U : qto14Op) (r : Tree) (v : qto14Vec Tree) :
    qto14Action (qto14Second U) (v.mapDomain (.fork r)) =
      (qto14Action U v).mapDomain (.fork r) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [Finsupp.mapDomain_add, map_add, hv, hw]
  | single x z =>
    simp [qto14Second, Finsupp.mapDomain_smul]

def qto14SecondSet (D : Tree → Prop) : Tree → Prop
  | .fork _ x => D x
  | _ => False

theorem qto14Second_biDefinite {U : qto14Op} {D R : Tree → Prop}
    (h : qto14BiDefinite U D R) :
    qto14BiDefinite (qto14Second U) (qto14SecondSet D) (qto14SecondSet R) := by
  classical
  rcases h with ⟨hd, hr⟩
  change qto14Action (qto14Dagger U) * qto14Action U = _ at hd
  constructor
  · change qto14Action (qto14Dagger (qto14Second U)) * qto14Action (qto14Second U) = _
    apply Finsupp.lhom_ext
    intro x z
    cases x with
    | leaf => simp [qto14Second, qto14Dagger, qto14SecondSet]
    | stem x => simp [qto14Second, qto14Dagger, qto14SecondSet]
    | fork r x =>
      have he : (Finsupp.single (.fork r x) z : qto14Vec Tree) =
          (Finsupp.single x z).mapDomain (.fork r) := by simp
      simp only [Module.End.mul_apply, qto14Second_dagger]
      rw [he, qto14Second_mapFork, qto14Second_mapFork]
      have hh := LinearMap.congr_fun hd (Finsupp.single x z)
      have hm := congrArg (fun v : qto14Vec Tree => v.mapDomain (Tree.fork r)) hh
      by_cases hx : D x <;> simpa [qto14SecondSet, hx] using hm
  · apply Finsupp.lhom_ext
    intro x z
    cases x with
    | leaf => simp [qto14Second, qto14Dagger, qto14SecondSet]
    | stem x => simp [qto14Second, qto14Dagger, qto14SecondSet]
    | fork r x =>
      have he : (Finsupp.single (.fork r x) z : qto14Vec Tree) =
          (Finsupp.single x z).mapDomain (.fork r) := by simp
      simp only [Module.End.mul_apply, qto14Second_dagger]
      rw [he, qto14Second_mapFork, qto14Second_mapFork]
      have hh := LinearMap.congr_fun hr (Finsupp.single x z)
      have hm := congrArg (fun v : qto14Vec Tree => v.mapDomain (Tree.fork r)) hh
      by_cases hx : R x <;> simpa [qto14SecondSet, hx] using hm

theorem qto14Partial_projection_pullback {α β : Type} (f : qto14Partial α β) (E : β → Prop) :
    (qto14Action (qto14Projection E)).comp (qto14Action (qto14PartialKernel f)) =
      (qto14Action (qto14PartialKernel f)).comp
        (qto14Action (qto14Projection (fun x => ∃ y, f.forward x = some y ∧ E y))) := by
  classical
  apply Finsupp.lhom_ext
  intro x z
  cases hx : f.forward x with
  | none => simp [qto14PartialKernel, qto14PartialColumn, hx]
  | some y =>
    by_cases hy : E y <;> simp [qto14PartialKernel, qto14PartialColumn, hx, hy]

def qto14RotDomain (D : Tree → Prop) (x : Tree) : Prop :=
  ∃ y, qto14RotPartial.forward x = some y ∧ qto14SecondSet D y

def qto14RotImage (y : Tree) : Prop := ∃ x, qto14RotPartial.backward y = some x

/-- **Rot has both basis projection identities under its explicit range-transport condition.** -/
theorem qto14Rot_biDefinite {U : qto14Op} {D R F : Tree → Prop}
    (h : qto14BiDefinite U D R)
    (hF : ∀ y, F y → qto14SecondSet R y)
    (htransport : qto14Action (qto14Projection qto14RotImage) *
        qto14Action (qto14Dagger (qto14Second U)) =
      qto14Action (qto14Dagger (qto14Second U)) * qto14Action (qto14Projection F)) :
    qto14BiDefinite (qto14Rot U) (qto14RotDomain D) F := by
  have hr := qto14Partial_biDefinite qto14RotPartial
  have hs := qto14Second_biDefinite h
  apply qto14BiDefinite_seq hr hs (D' := qto14RotDomain D) (F' := F)
  · rintro x ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  · exact hF
  · exact qto14Partial_projection_pullback qto14RotPartial (qto14SecondSet D)
  · exact htransport

end Gat
end TreeCalculus
