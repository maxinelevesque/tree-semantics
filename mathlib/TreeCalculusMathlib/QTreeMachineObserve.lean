/-
# Success projection of the actual finite complete-register machine

**qtm14ReturnColumn** reads only a returned configuration with the specified
output program, retaining its output tree. **qtm14ReturnProjection** extends
this map linearly over the actual finite parked register. Every running
internal state and every labelled parked failure has zero observation.

Not proved here. A success projection alone is not a correctness equation.
Its agreement with a source kernel requires the separately checked finite
clock, local execution tree, register bound and parking budget.
-/
import TreeCalculusMathlib.QTreeMachineControlBasis

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14ObserveIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14ReturnColumn (n M : Nat) (out : Tree) :
    qtm14Parked (qtm14QBoundPartial n) M → qto14Vec Tree
  | .run ⟨.ret p y, _⟩ => if p = out then Finsupp.single y 1 else 0
  | _ => 0

def qtm14ReturnProjection (n M : Nat) (out : Tree) :
    (qtm14Parked (qtm14QBoundPartial n) M → ℂ) →ₗ[ℂ] qto14Vec Tree where
  toFun := fun v => ∑ x, v x • qtm14ReturnColumn n M out x
  map_add' := by
    intro v w
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem qtm14ReturnProjection_basis (n M : Nat) (out : Tree)
    (x : qtm14Parked (qtm14QBoundPartial n) M) :
    qtm14ReturnProjection n M out (Pi.single x 1) = qtm14ReturnColumn n M out x := by
  classical
  change (∑ y : qtm14Parked (qtm14QBoundPartial n) M,
    (Pi.single x (1 : ℂ) : qtm14Parked (qtm14QBoundPartial n) M → ℂ) y •
      qtm14ReturnColumn n M out y) = _
  rw [Fintype.sum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

@[simp] theorem qtm14ReturnProjection_park (n M : Nat) (out : Tree)
    (x : qtm14Terminal (qtm14QBoundPartial n)) (j : Fin M) :
    qtm14ReturnProjection n M out (Pi.single (.park x j) 1) = 0 := by
  rw [qtm14ReturnProjection_basis]
  rfl

@[simp] theorem qtm14ReturnProjection_internal (n M : Nat) (out : Tree) (b : Bool)
    (s : qtm14State) (h : qtm14QBound n (.run b s)) :
    qtm14ReturnProjection n M out (Pi.single (.run ⟨.run b s, h⟩) 1) = 0 := by
  rw [qtm14ReturnProjection_basis]
  rfl

@[simp] theorem qtm14ReturnProjection_return (n M : Nat) (out : Tree) (y : Tree)
    (h : qtm14QBound n (.ret out y)) :
    qtm14ReturnProjection n M out (Pi.single (.run ⟨.ret out y, h⟩) 1) = Finsupp.single y 1 := by
  rw [qtm14ReturnProjection_basis]
  simp [qtm14ReturnColumn]

end

end Gat
end TreeCalculus
