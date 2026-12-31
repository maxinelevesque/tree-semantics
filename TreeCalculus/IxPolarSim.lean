/-
# Structural simulation of the finite textual delta/epsilon fragment

This chain preserves the finite linear fully covered textual fragment,
constructs structural representatives under `R`, and proves their `WF`,
polarity, enabledness and normality. **`R.forward`** and **`R.backward`**
simulate all six interactions with canonical Ix creation names and the
actual firing pair. **`forwardSimulation`** and **`backwardSimulation`**
discharge the one-step obligations. Exact-length runs, finishing-count
uniqueness, tree copying and the ordinary run reaching a textual shortcut
transfer unconditionally through `R`.

Not proved here. Literal textual normal-form equality or the literal textual
diamond is not inferred from graph equality. No primitive Ix shortcut,
independent graph-shortcut soundness, or general unpolarized readback is
claimed.
-/
import TreeCalculus.IxPolarSimTransfer
import TreeCalculus.IxPolarSimCopyLeaf
import TreeCalculus.IxPolarSimResidual
import TreeCalculus.IxPolarSimSurgery
import TreeCalculus.IxPolarSimSubst
