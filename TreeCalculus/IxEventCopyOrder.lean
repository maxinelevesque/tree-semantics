/-
# Copying has exactly the strict ancestor order of the input tree

**`copy_causes_iff`** identifies the unchanged operational `Causes` relation,
on occurring labels, with strict structural ancestry in `copyLabelTree t`.
Positive edges follow from actual creation of child duplicators. Negative
edges are excluded by two actual finishing runs that traverse all siblings in
opposite orders. Thus rewiring introduces no additional causal edges in this
closed copying example, although it can do so for general nets.

**`copy_labels_length`** records exactly `Tree.size t` distinct node labels.
`copy_parentCauses` exposes the immediate creation dependencies used by the
span theorem. These results hold for arbitrary finite constructor trees.

Not proved here. Erasure, arbitrary-context causal decomposition, and infinite
producer structures are not covered. The depth and processor consequences are
assembled in subsequent modules.
-/
import TreeCalculus.IxEventCopyRun
import TreeCalculus.IxEventCopyCauses

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- Immediate copy dependencies are forced by canonical creation names. -/
theorem copy_parentCauses (t : Tree) :
    (copyLabelTree t).ParentCauses eagerTable (copyNet t) :=
  traceTree_parentCauses eagerTable_wellFormed eagerTable_deterministic
    (copyNet_wf t) (copyNet_made t) t (.base 0) (ofTreeNames t 1)
    (fun e he => (copy_occurs_iff t e).mpr he)

/-- **The causal order of closed copying is exactly strict tree ancestry.**
Both labels must occur; `Causes` on absent labels has a different meaning. -/
theorem copy_causes_iff (t : Tree) {a b : Label}
    (ha : Occurs eagerTable (copyNet t) a) (hb : Occurs eagerTable (copyNet t) b) :
    Causes eagerTable (copyNet t) a b ↔ (copyLabelTree t).ancestor a b := by
  constructor
  · intro hc
    obtain ⟨G, hf, hn⟩ := copy_traversal t false
    obtain ⟨H, hr, hm⟩ := copy_traversal t true
    exact (copyLabelTree t).both_before_below (copy_labels_nodup t)
      ((copy_occurs_iff t a).mp ha) ((copy_occurs_iff t b).mp hb)
      (hc _ G hf hn) (hc _ H hr hm)
  · exact (copyLabelTree t).below_causes (copy_labels_nodup t) (copy_parentCauses t)

/-- A labelled tree has one list entry per constructor, in either traversal. -/
theorem LabelTree.labels_length {t : Tree} (c : LabelTree t) (rev : Bool) :
    (c.labels rev).length = treeSize t := by
  induction c with
  | leaf => rfl
  | stem e c ih => simp [LabelTree.labels, ih, treeSize, Nat.add_comm]
  | fork e l r ihl ihr =>
    cases rev <;> simp [LabelTree.labels, ihl, ihr, treeSize, Nat.add_comm]

/-- Both actual canonical traversals contain exactly the input node count. -/
theorem copy_labels_length (t : Tree) (rev : Bool) :
    ((copyLabelTree t).labels rev).length = t.size := by
  rw [LabelTree.labels_length, treeSize_eq_size]

end TreeCalculus.Ix.Event.Copy
