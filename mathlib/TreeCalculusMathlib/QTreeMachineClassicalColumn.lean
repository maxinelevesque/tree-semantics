/-
# Every retained original classical edge is an exact quantum basis column

**qtm14ClassicalStep_matrix** connects the full classical machine, including
eval and Bw, to the actual finite Ustep=C*P. Successful original transitions
are preserved by the wire extension, and their targets are outside all
controlled root and phase supports.

Not proved here. This is a whole-column single-step theorem with explicit
both-endpoint bounds. Synchronized source correctness and success projection
of finite powers are separate results.
-/
import TreeCalculusMathlib.QTreeMachineControlBasis
import TreeCalculus.QTreeMachineClassicalPorts

namespace TreeCalculus
namespace Gat

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14ClassicalColumnIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14ClassicalStep_matrix (n M : Nat) (hM : 0 < M) {c d : qtm14Cfg}
    (h : qtm14Step c = some d) (hc : qtm14QBound n c) (hd : qtm14QBound n d) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (.run ⟨c, hc⟩) 1) =
      Pi.single (.run ⟨d, hd⟩) 1 := by
  have he := qtm14QStep_classical h
  have hb : (qtm14QBoundPartial n).forward ⟨c, hc⟩ = some ⟨d, hd⟩ := by
    change qtm14RestrictForward qtm14QPartial (qtm14QBound n) _ = _
    simp [qtm14RestrictForward, qtm14QPartial, he, hd]
  rw [qtm14QuantumStep_edge n M hM hb]
  rcases qtm14ClassicalTarget_quiet h with ⟨hf, hr, hp⟩
  apply qtm14Control_quiet
  · exact congrArg qtm14Parked.run (Subtype.ext hf)
  · exact congrArg qtm14Parked.run (Subtype.ext hr)
  · change (match qtm14PhasePort d with
      | some false => qto14Omega | some true => star qto14Omega | none => 1) = 1
    rw [hp]

end

end Gat
end TreeCalculus
