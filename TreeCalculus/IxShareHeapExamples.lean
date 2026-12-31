/-
# Concrete charges of two common applications on the addressed heap

**`linear_heap`** computes leaf applied to leaf at zero dispatches, 70 charged
steps, 26 allocated unary words, and one fresh constructor cell.
**`Repeated.heap_count`** computes S memoEx memoEx applied to leaf at two
dispatches, 799 charged steps, 155 allocated words, and one fresh cell.
Both observations retain the expanded output of the actual evaluator.

Not proved here. These are evaluation-only charges on preencoded inputs;
conversion and output serialization are excluded. They measure the specified
round-15 unary-address list machine, not physical implementation time.
-/
import TreeCalculus.IxShareRepeatCore

namespace TreeCalculus.Ix.Share

theorem linear_heap : heapObservation 1 .leaf .leaf =
    some ⟨some (.stem .leaf), 0, 70, 26, 1⟩ := by decide +kernel

namespace Repeated

theorem heap_count : heapObservation 3 function .leaf =
    some ⟨some (.stem .leaf), 2, 799, 155, 1⟩ := by decide +kernel

end Repeated

end TreeCalculus.Ix.Share
