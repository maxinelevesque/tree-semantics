/-
# Finiteness of the corrected complete quantum register bound

**qtm14QCfgInjection** embeds the mode-padded subtype into the finite actual
full-register subtype. **qtm14QCfgFintype** supplies a finite enumeration,
so charging mode padding does not forget actual mode information.

Not proved here. The finite type is not a global execution bound or a
quantum unitary theorem; endpoint restriction and controlled ports remain
explicit in the subsequent machine construction.
-/
import TreeCalculusMathlib.QTreeMachineBound
import TreeCalculus.QTreeMachineQBound

namespace TreeCalculus
namespace Gat

def qtm14QCfgInjection (n : Nat) (c : {c // qtm14QBound n c}) : {c // qtm14CfgBound n c} :=
  ⟨c.val, qtm14QBound_actual c.property⟩

theorem qtm14QCfgInjection_injective (n : Nat) : Function.Injective (qtm14QCfgInjection n) := by
  intro c d h
  apply Subtype.ext
  exact congrArg (fun z : {c // qtm14CfgBound n c} => z.val) h

@[instance_reducible] noncomputable def qtm14QCfgFintype (n : Nat) : Fintype {c // qtm14QBound n c} := by
  letI := qtm14CfgFintype n
  exact Fintype.ofInjective (qtm14QCfgInjection n) (qtm14QCfgInjection_injective n)

end Gat
end TreeCalculus
