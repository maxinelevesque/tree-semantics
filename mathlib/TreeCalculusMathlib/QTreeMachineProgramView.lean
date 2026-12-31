/-
# Source constructor data recovered from an independently checked clock

**qtm14ProgramView** exposes the current source constructor and its timed
children. **qtm14ProgramView_exists** derives this finite constructor data
from every qtm14TimedProg; it assumes no execution or operator equation.

Not proved here. A chosen view is typed control data, not the executable
machine or the synchronized correctness theorem. The actual machine maps
remain the previously defined computable QStep/QUnstep functions.
-/
import TreeCalculusMathlib.QTreeMachineTyped

namespace TreeCalculus
namespace Gat

inductive qtm14ProgramView : qtm14TimedProg → Type where
  | stem : qtm14ProgramView qtm14TStem
  | push (u) : qtm14ProgramView (qtm14TPush u)
  | root : qtm14ProgramView qtm14TRoot
  | phase : qtm14ProgramView qtm14TPhase
  | rot (p) : qtm14ProgramView (qtm14TimedRot p)
  | seq (p q) : qtm14ProgramView (qtm14TimedSeq p q)
  | tri (a b c) (hab : a.ticks = b.ticks) (hac : a.ticks = c.ticks) :
      qtm14ProgramView (qtm14TimedTri a b c hab hac)
  | backward (body t) (h : qtm14BodyClock body t) :
      qtm14ProgramView (qtm14TimedBack body t h)

theorem qtm14ProgramView_exists (p : qtm14TimedProg) : Nonempty (qtm14ProgramView p) := by
  rcases p with ⟨prog, t, h⟩
  cases h with
  | forward h =>
    cases h with
    | stem => exact ⟨.stem⟩
    | push u => exact ⟨.push u⟩
    | root => exact ⟨.root⟩
    | phase => exact ⟨.phase⟩
    | rot ha => exact ⟨.rot ⟨_, _, ha⟩⟩
    | seq ha hb => exact ⟨.seq ⟨_, _, ha⟩ ⟨_, _, hb⟩⟩
    | tri ha hb hc => exact ⟨.tri ⟨_, _, ha⟩ ⟨_, _, hb⟩ ⟨_, _, hc⟩ rfl rfl⟩
  | backward h => exact ⟨.backward _ _ h⟩

noncomputable def qtm14ProgramViewOf (p : qtm14TimedProg) : qtm14ProgramView p :=
  Classical.choice (qtm14ProgramView_exists p)

end Gat
end TreeCalculus
