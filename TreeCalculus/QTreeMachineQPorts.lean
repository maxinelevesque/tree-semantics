/-
# Root control flips preserve the corrected mode-padded bound

**qtm14QRootFlipF_size**, **qtm14QRootFlipR_size** retain the size of the
complete register after mode padding. Thus both bit values in each actual
controlled root block satisfy exactly the same quantum bound.

Not proved here. These local closure equations do not establish finite
matrix unitarity or synchronized source correctness.
-/
import TreeCalculus.QTreeMachineQBound
import TreeCalculus.QTreeMachinePorts

namespace TreeCalculus
namespace Gat

theorem qtm14QRootFlipF_size (c : qtm14Cfg) :
    (qtm14CfgCode (qtm14QCanon (qtm14RootFlipF c))).size =
      (qtm14CfgCode (qtm14QCanon c)).size := by
  unfold qtm14RootFlipF
  repeat first | split
  all_goals rfl

theorem qtm14QRootFlipR_size (c : qtm14Cfg) :
    (qtm14CfgCode (qtm14QCanon (qtm14RootFlipR c))).size =
      (qtm14CfgCode (qtm14QCanon c)).size := by
  unfold qtm14RootFlipR
  repeat first | split
  all_goals rfl

end Gat
end TreeCalculus
