/-
# No parked or unintended permutation edge enters an active control block

**qtm14ActivePort_predecessor** identifies the unique actual bounded
permutation predecessor of every active port. **qtm14ActivePort_noPark**
excludes every parked state, including the final reentry clock position.
The padded bound is essential: the corresponding raw node bound need not
retain a reverse port's wire predecessor.

Not proved here. These are exact port-separation facts for the actual
advancing permutation, rather than a source-denotation or timing theorem.
-/
import TreeCalculusMathlib.QTreeMachineControlBasis
import TreeCalculus.QTreeMachineActive

namespace TreeCalculus
namespace Gat

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype

def qtm14BoundWireSource (n : Nat) (d : {c // qtm14QBound n c})
    (h : qtm14ActivePort d.val) : {c // qtm14QBound n c} :=
  ⟨qtm14WireSource d.val, (qtm14ActivePort_bound h n).mpr d.property⟩

theorem qtm14ActivePort_predecessor (n M : Nat) (hM : 0 < M)
    (d : {c // qtm14QBound n c}) (h : qtm14ActivePort d.val)
    (x : qtm14Parked (qtm14QBoundPartial n) M) :
    qtm14QParkPerm n M hM x = .run d ↔ x = .run (qtm14BoundWireSource n d h) := by
  have he : (qtm14QBoundPartial n).forward (qtm14BoundWireSource n d h) = some d := by
    have hw := qtm14QStep_wire (qtm14ActivePort_wire h)
    change qtm14RestrictForward qtm14QPartial (qtm14QBound n) _ = _
    simp [qtm14RestrictForward, qtm14QPartial, qtm14BoundWireSource, hw, d.property]
  have hp := qtm14QPark_agrees n M hM he
  constructor
  · intro hx
    exact (qtm14QParkPerm n M hM).injective (hx.trans hp.symm)
  · intro hx
    rw [hx]
    exact hp

theorem qtm14ActivePort_noPark (n M : Nat) (hM : 0 < M)
    (d : {c // qtm14QBound n c}) (h : qtm14ActivePort d.val)
    (x : qtm14Terminal (qtm14QBoundPartial n)) (j : Fin M) :
    qtm14QParkPerm n M hM (.park x j) ≠ .run d := by
  intro he
  have hx := (qtm14ActivePort_predecessor n M hM d h (.park x j)).mp he
  cases hx

end

end Gat
end TreeCalculus
