/-
# The actual finite bounded advancing parked machine

**qtm14CfgFintype** derives finiteness of complete bounded configurations
from the faithful register. **qtm14BoundParkPerm** is the actual parked
permutation of the endpoint-guarded machine. **qtm14BoundPark_agrees**
preserves each successful bounded step; **qtm14BoundPark_advances** proves
its square is not identity on a concrete seq-program state.

Not proved here. The parking complement pairing is noncomputably selected
from equal finite cardinalities. Controlled quantum blocks and synchronized
operator agreement are subsequent theorems; no unbounded halting claim is made.
-/
import TreeCalculusMathlib.QTreeMachinePark
import TreeCalculus.QTreeMachineExample
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pi

namespace TreeCalculus
namespace Gat

@[instance_reducible] noncomputable def qtm14CfgFintype (n : Nat) :
    Fintype {c // qtm14CfgBound n c} :=
  Fintype.ofInjective (qtm14CfgEnc n) (fun _ _ h => qtm14CfgEnc_injective n h)

section

attribute [local instance] qtm14CfgFintype

noncomputable def qtm14BoundParkPerm (n M : Nat) (hM : 0 < M) :
    qtm14Parked (qtm14BoundPartial (qtm14CfgBound n)) M ≃
      qtm14Parked (qtm14BoundPartial (qtm14CfgBound n)) M :=
  qtm14ParkEquiv (qtm14BoundPartial (qtm14CfgBound n)) M hM

@[instance_reducible] noncomputable def qtm14BoundParkFintype (n M : Nat) :
    Fintype (qtm14Parked (qtm14BoundPartial (qtm14CfgBound n)) M) :=
  qtm14ParkedFintype (qtm14BoundPartial (qtm14CfgBound n)) M

theorem qtm14BoundPark_agrees (n M : Nat) (hM : 0 < M)
    {x y : {c // qtm14CfgBound n c}} (h : qtm14BoundStep (qtm14CfgBound n) x = some y) :
    qtm14BoundParkPerm n M hM (.run x) = .run y :=
  qtm14Park_agrees (qtm14BoundPartial (qtm14CfgBound n))
    (qtm14FiniteComplement (qtm14BoundPartial (qtm14CfgBound n))) M hM h

theorem qtm14BoundPark_inverse (n M : Nat) (hM : 0 < M)
    (x : qtm14Parked (qtm14BoundPartial (qtm14CfgBound n)) M) :
    (qtm14BoundParkPerm n M hM).symm (qtm14BoundParkPerm n M hM x) = x :=
  (qtm14BoundParkPerm n M hM).symm_apply_apply x

theorem qtm14BoundPark_advances (M : Nat) (hM : 0 < M) :
    qtm14Iter (qtm14BoundParkPerm 128 M hM) 2 (.run qtm14SeqBoundStart) =
      .run qtm14SeqBoundSecond ∧
    qtm14Iter (qtm14BoundParkPerm 128 M hM) 2 (.run qtm14SeqBoundStart) ≠
      .run qtm14SeqBoundStart := by
  have h1 := qtm14BoundPark_agrees 128 M hM qtm14SeqBound_edge1
  have h2 := qtm14BoundPark_agrees 128 M hM qtm14SeqBound_edge2
  have he : qtm14Iter (qtm14BoundParkPerm 128 M hM) 2 (.run qtm14SeqBoundStart) =
      .run qtm14SeqBoundSecond := by
    change qtm14BoundParkPerm 128 M hM (qtm14BoundParkPerm 128 M hM (.run qtm14SeqBoundStart)) = _
    rw [h1, h2]
  refine ⟨he, ?_⟩
  rw [he]
  intro h
  exact qtm14SeqBound_distinct (qtm14Parked.run.inj h)

theorem qtm14BoundPark_noReentry (n M : Nat) (hM : 0 < M)
    (x : qtm14Terminal (qtm14BoundPartial (qtm14CfgBound n)))
    (T : Nat) (hT : T < M) (y : {c // qtm14CfgBound n c}) :
    qtm14Iter (qtm14BoundParkPerm n M hM) T (.park x ⟨0, hM⟩) ≠ .run y :=
  qtm14NoReentry (qtm14BoundPartial (qtm14CfgBound n))
    (qtm14FiniteComplement (qtm14BoundPartial (qtm14CfgBound n))) M hM x T hT y

end

end Gat
end TreeCalculus
