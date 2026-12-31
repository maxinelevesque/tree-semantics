/-
# Controlled root flips preserve the complete-register bound

**qtm14RootFlipF**, **qtm14RootFlipR** swap the actual root bit ports only
at the forward and reverse quantum wire outputs. Both maps are involutions
and preserve the full configuration register's size.

Not proved here. These flips select the controlled two-dimensional blocks;
the desired root gate is their complex linear combination, not a flip.
Phase control and synchronized correctness are separate obligations.
-/
import TreeCalculus.QTreeMachineWire
import TreeCalculus.QTreeMachineCode

namespace TreeCalculus
namespace Gat

open Tree

def qtm14RootFlipF : qtm14Cfg → qtm14Cfg
  | .run false ⟨.leave, .fork (.stem (.stem .leaf)) .leaf,
      .fork (.fork .leaf .leaf) r, fs⟩ =>
      .run false ⟨.leave, qtm14Root, .fork (.stem (.stem .leaf)) r, fs⟩
  | .run false ⟨.leave, .fork (.stem (.stem .leaf)) .leaf,
      .fork (.stem (.stem .leaf)) r, fs⟩ =>
      .run false ⟨.leave, qtm14Root, .fork (.fork .leaf .leaf) r, fs⟩
  | c => c

def qtm14RootFlipR : qtm14Cfg → qtm14Cfg
  | .run true ⟨.enter, .fork (.stem (.stem .leaf)) .leaf,
      .fork (.fork .leaf .leaf) r, fs⟩ =>
      .run true ⟨.enter, qtm14Root, .fork (.stem (.stem .leaf)) r, fs⟩
  | .run true ⟨.enter, .fork (.stem (.stem .leaf)) .leaf,
      .fork (.stem (.stem .leaf)) r, fs⟩ =>
      .run true ⟨.enter, qtm14Root, .fork (.fork .leaf .leaf) r, fs⟩
  | c => c

theorem qtm14RootFlipF_involutive (c : qtm14Cfg) : qtm14RootFlipF (qtm14RootFlipF c) = c := by
  conv => lhs; arg 1; unfold qtm14RootFlipF
  split
  · rfl
  · rfl
  · simp_all [qtm14RootFlipF]

theorem qtm14RootFlipR_involutive (c : qtm14Cfg) : qtm14RootFlipR (qtm14RootFlipR c) = c := by
  conv => lhs; arg 1; unfold qtm14RootFlipR
  split
  · rfl
  · rfl
  · simp_all [qtm14RootFlipR]

theorem qtm14RootFlipF_size (c : qtm14Cfg) :
    (qtm14CfgCode (qtm14RootFlipF c)).size = (qtm14CfgCode c).size := by
  unfold qtm14RootFlipF
  repeat first | split
  all_goals rfl

theorem qtm14RootFlipR_size (c : qtm14Cfg) :
    (qtm14CfgCode (qtm14RootFlipR c)).size = (qtm14CfgCode c).size := by
  unfold qtm14RootFlipR
  repeat first | split
  all_goals rfl

end Gat
end TreeCalculus
