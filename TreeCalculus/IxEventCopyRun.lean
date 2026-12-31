/-
# Both canonical traversals execute as closed copy computations

**`trace_at`** assembles the context-local labelled leaf, stem, and two fork
proofs. **`copy_traversal`** gives a finishing run of the closed copy net for
either sibling order. **`copy_occurs_iff`** identifies the intrinsic event
carrier with the labels of the canonical tree: exactly one event per original
constructor. `copyLabelTree` is the common node labelling of these traversals.

Not proved here. Event membership alone does not determine causality. The
ancestor-order and exact-span identifications are proved separately using
both traversals and the necessary creation dependencies.
-/
import TreeCalculus.IxEventCopyTraceReverse

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- Both depth-first enumerations satisfy the full local copy contract. -/
theorem trace_at (t : Tree) (rev : Bool) : TraceAt t rev := by
  induction t with
  | leaf =>
    intro N d ns q₀ q₁ hw hd hr _ _ hq₀ hq₁ hout
    obtain ⟨G, ns₀, ns₁, hs, h₀, h₁, hn, hc⟩ :=
      trace_leaf_local N d ns q₀ q₁ hw hd hr hq₀ hq₁ hout
    exact ⟨G, ns₀, ns₁, hs, h₀, h₁, hn, hc⟩
  | stem t ih => exact trace_stem_of ih
  | fork t u iht ihu =>
    cases rev with
    | false => exact trace_fork_of iht ihu
    | true => exact trace_fork_reverse_of iht ihu

/-- Event at each node: the constructor keeps its input base name, and its
copying duplicator is either base zero or a canonical child of its parent. -/
def copyLabelTree (t : Tree) : LabelTree t := traceTree t (.base 0) (ofTreeNames t 1)

/-- Only producers remain after a closed, garbage-free local copy. -/
theorem copy_result_normal {t : Tree} {G : Net treeSig} {ns₀ ns₁ : List Name}
    (h₀ : Region G (.free 0) t ns₀) (h₁ : Region G (.free 1) t ns₁)
    (hc : LocalChange (copyNet t) G (.base 0 :: ofTreeNames t 1) (ns₀ ++ ns₁)) :
    Normal eagerTable G := by
  have support := change_support hc (copyNet_agents t)
  apply normal_of_producers
  intro a k ha
  have hm := (support a).mp (by rw [ha]; rfl)
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨l, hl, hp⟩ := h₀.shape.producers a hm
    cases ha.symm.trans hl
    exact hp
  · obtain ⟨l, hl, hp⟩ := h₁.shape.producers a hm
    cases ha.symm.trans hl
    exact hp

/-- Both opposite traversals are actual finishing net runs. -/
theorem copy_traversal (t : Tree) (rev : Bool) :
    ∃ G, Run eagerTable (copyNet t) ((copyLabelTree t).labels rev) G ∧
      Normal eagerTable G := by
  obtain ⟨hr, hn⟩ := copyNet_region t
  obtain ⟨G, ns₀, ns₁, hs, h₀, h₁, _, hc⟩ := trace_at t rev
    (copyNet t) (.base 0) (ofTreeNames t 1) (.free 0) (.free 1)
    (copyNet_wf t) rfl hr hn (by decide)
    (copyNet_edge t (by simp [copyLinks]))
    (copyNet_edge t (by simp [copyLinks]))
    (by intro a _; simp [Port.owner])
  exact ⟨G, hs, copy_result_normal h₀ h₁ hc⟩

/-- Either traversal reaches the same literal named normal form as any other
finishing witness. -/
theorem copy_traversal_to (t : Tree) (rev : Bool)
    (c : Finishing eagerTable (copyNet t)) :
    Run eagerTable (copyNet t) ((copyLabelTree t).labels rev) c.target := by
  obtain ⟨G, hr, hn⟩ := copy_traversal t rev
  have he := (eager_unique (copyNet_wf t) c.run.steps c.normal hr.steps hn).2
  exact he ▸ hr

/-- Exactly one intrinsic event is assigned to each node of the input tree. -/
theorem copy_occurs_iff (t : Tree) (e : Label) :
    Occurs eagerTable (copyNet t) e ↔ e ∈ (copyLabelTree t).labels false := by
  obtain ⟨G, hr, hn⟩ := copy_traversal t false
  exact event_invariance eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) hr hn e

/-- Canonical node labels are distinct, so they identify nodes unambiguously. -/
theorem copy_labels_nodup (t : Tree) : ((copyLabelTree t).labels false).Nodup := by
  obtain ⟨G, hr, _⟩ := copy_traversal t false
  exact hr.nodup eagerTable_wellFormed (copyNet_wf t)

/-- In a region, the right-hand names of the copy events are exactly the
original constructor names, in their original preorder. -/
theorem traceTree_constructorNames {M : Net treeSig} {q : Port} {t : Tree}
    {ns : List Name} (hr : RegionShape M q t ns) (d : Name) :
    ((traceTree t d ns).labels false).map Prod.snd = ns := by
  induction hr generalizing d with
  | leaf hw hk => rfl
  | stem hw hk ht ih =>
    simpa only [traceTree_stem, LabelTree.labels, List.map_cons] using
      congrArg (fun names => _ :: names) (ih _)
  | @fork q b t u us vs hw hk ht hu iht ihu =>
    rw [traceTree_fork t u d b us vs ht.length]
    simp only [LabelTree.labels, Bool.false_eq_true, ite_false, List.map_cons,
      List.map_append, iht, ihu]

/-- Every original base constructor is consumed by its unique node's copy
interaction; the producer-name enumeration retains the input preorder. -/
theorem copy_constructorNames (t : Tree) :
    (((copyLabelTree t).labels false).map Prod.snd) = ofTreeNames t 1 :=
  traceTree_constructorNames (copyNet_region t).1.shape (.base 0)

/-- All agents in a base presentation are initially distinct from creation names. -/
theorem baseStore_made (ks : List Kind) (i : Nat) (a b : Name) (k : Nat) :
    baseStore ks i (.made a b k) = none := by
  induction ks generalizing i with
  | nil => rfl
  | cons c cs ih => simpa [baseStore] using ih (i + 1)

/-- Every child duplicator of a copy trace is absent at the initial input. -/
theorem copyNet_made (t : Tree) (a b : Name) (k : Nat) :
    (copyNet t).agents (.made a b k) = none := baseStore_made _ _ a b k

end TreeCalculus.Ix.Event.Copy
