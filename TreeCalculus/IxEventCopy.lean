/-
# Closed duplication inputs and their exact intrinsic work

**`copyNet`** places a base-named duplicator against a base-named constructor
region, with its two outputs at free ports zero and one. **`copyNet_wf`**
checks the full substrate invariant. **`copy_finishes`** obtains two disjoint
copies, exact result support, and a normal form in exactly `Tree.size t`
interactions from F2's context-local copy theorem. **`copy_work`** identifies
that count with the cardinality of the intrinsic event carrier for every
finishing witness.

Like `INet.copy_tree` in `Nets.lean`, this counts one interaction per tree
node. The representation here is the general port-graph substrate with
canonical creation names; no translation from that older term-net theorem
is assumed. Leaves have `TC.treeDepth` zero, so the prospective span formula
is `treeDepth t + 1`, not `treeDepth t`.

Not proved here. Node-by-node event identification, exact causal tree order,
and the depth formula for span are separate obligations. This module proves
normalization and exact work, not the depth formula.
-/
import TreeCalculus.IxTreeCopyAll
import TreeCalculus.IxEventRounds

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- Finite base presentation with an arbitrary number of free ports. -/
def baseNetMany (ks : List Kind) (links : List (Port × Port)) (arity : Nat) :
    Net treeSig where
  agents := baseStore ks 0
  wire := wireOf links
  interface := arity
  loops := 0

/-- Exact linear port coverage also certifies presentations with zero or two
free ports, as needed for erasure and copying. -/
theorem baseNetMany_wf (ks : List Kind) (links : List (Port × Port)) (arity : Nat)
    (h : (wireEnds links).Perm
      ((List.range arity).map Port.free ++ basePorts ks 0)) :
    WF (baseNetMany ks links arity) := by
  have nd : ((List.range arity).map Port.free ++ basePorts ks 0).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map Port.free
      (fun _ _ hne he => hne (Port.free.inj he)) List.nodup_range,
      basePorts_nodup _ _, ?_⟩
    intro p hp q hq he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    subst q
    obtain ⟨j, hj, _, _⟩ := basePorts_owner hq
    cases hj
  constructor
  · exact ⟨(List.range' 0 ks.length).map Name.base, baseStore_support ks 0⟩
  · exact wireOf_valid (h.nodup_iff.mpr nd)
  · intro p
    change (wireOf links p).isSome ↔ HasPort (baseNetMany ks links arity) p
    rw [wireOf_support, h.mem_iff, List.mem_append]
    cases p with
    | principal n =>
      simp only [List.mem_map, reduceCtorEq, and_false, exists_false, false_or]
      change (Port.principal n ∈ basePorts ks 0) ↔ (baseStore ks 0 n).isSome
      exact basePorts_coverage ks 0 (.principal n)
    | auxiliary n i =>
      simp only [List.mem_map, reduceCtorEq, and_false, exists_false, false_or]
      change (Port.auxiliary n i ∈ basePorts ks 0) ↔
        ∃ k, baseStore ks 0 n = some k ∧ i < treeSig.arity k
      exact basePorts_coverage ks 0 (.auxiliary n i)
    | free i => simp [HasPort, baseNetMany, basePorts_coverage]
  · intro a b ha hb hab
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((baseStore_support ks 0 a).mp ha)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ((baseStore_support ks 0 b).mp hb)
    simpa [Name.ancestors] using hab

/-- Copy input edges: two exposed outputs followed by the value region. -/
def copyLinks (t : Tree) : List (Port × Port) :=
  [(.free 0, .auxiliary (.base 0) 0), (.free 1, .auxiliary (.base 0) 1)] ++
    ofTreeLinks t 1 (.principal (.base 0))

/-- A closed copy problem; its only boundary is the two result ports. -/
def copyNet (t : Tree) : Net treeSig :=
  baseNetMany (.D :: (ofTree t).kinds) (copyLinks t) 2

/-- The finite edge list uses precisely every valid input port once. -/
theorem copyLinks_ports (t : Tree) :
    (wireEnds (copyLinks t)).Perm
      ([.free 0, .free 1] ++ basePorts (.D :: (ofTree t).kinds) 0) := by
  have ht := (ofTree t).links_ports 1 (.principal (.base 0))
  have hp := ht.cons (.auxiliary (.base 0) 1) |>.cons (.free 1)
    |>.cons (.auxiliary (.base 0) 0) |>.cons (.free 0)
  have reorder :
      ([Port.free 0, .auxiliary (.base 0) 0, .free 1,
        .auxiliary (.base 0) 1, .principal (.base 0)]).Perm
      [.free 0, .free 1, .principal (.base 0),
        .auxiliary (.base 0) 0, .auxiliary (.base 0) 1] := by decide
  simpa [copyLinks, ofTreeLinks, wireEnds_append, wireEnds, basePorts,
    cellPorts, treeSig, List.range_succ] using
    hp.trans (reorder.append_right (basePorts (ofTree t).kinds 1))

/-- Copying starts from a well-formed general interaction net. -/
theorem copyNet_wf (t : Tree) : WF (copyNet t) := by
  apply baseNetMany_wf
  simpa [List.range_succ] using copyLinks_ports t

/-- Every described input edge appears in the actual involutive wiring. -/
theorem copyNet_edge (t : Tree) {p q : Port} (h : (p, q) ∈ copyLinks t) :
    (copyNet t).wire p = some q := by
  apply wireOf_edge _ h
  apply (copyLinks_ports t).nodup_iff.mpr
  apply List.nodup_append.mpr
  refine ⟨by decide, basePorts_nodup _ _, ?_⟩
  intro p hp q hq he
  subst q
  obtain ⟨i, hi, _, _⟩ := basePorts_owner hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> cases hi

/-- Exact constructor-region certificate and distinct initial support. -/
theorem copyNet_region (t : Tree) :
    Region (copyNet t) (.principal (.base 0)) t (ofTreeNames t 1) ∧
      (.base 0 :: ofTreeNames t 1).Nodup := by
  have hs : RegionShape (copyNet t) (.principal (.base 0)) t (ofTreeNames t 1) := by
    apply ofTree_regionShape
    · intro a k ha
      exact baseStore_cons_tail ha
    · intro p q hpq
      apply copyNet_edge
      exact List.mem_append_right _ hpq
  have hn : .base 0 ∉ ofTreeNames t 1 := by
    intro ha
    obtain ⟨j, he, hl, _⟩ := ofTreeNames_bound ha
    simp only [Name.base.injEq] at he
    omega
  refine ⟨⟨hs, ofTreeNames_nodup _ _, ?_⟩,
    List.nodup_cons.mpr ⟨hn, ofTreeNames_nodup _ _⟩⟩
  intro a ha he
  exact hn ((Option.some.inj he) ▸ ha)

/-- Initial support consists of the duplicator and precisely the input tree. -/
theorem copyNet_agents (t : Tree) (a : Name) :
    ((copyNet t).agents a).isSome ↔ a ∈ .base 0 :: ofTreeNames t 1 := by
  change (baseStore (.D :: (ofTree t).kinds) 0 a).isSome ↔
    a ∈ .base 0 :: ofTreeNames t 1
  rw [baseStore_support]
  simp only [List.length_cons, List.range'_succ, List.map_cons]
  rfl

/-- Exact replacement gives exact final support whenever it accounts for all
initial agents. This also applies to an empty erasure result. -/
theorem change_support {N G : Net treeSig} {before after : List Name}
    (h : LocalChange N G before after)
    (hs : ∀ a, (N.agents a).isSome ↔ a ∈ before) (a : Name) :
    (G.agents a).isSome ↔ a ∈ after := by
  constructor
  · intro ha
    by_cases he : a ∈ after
    · exact he
    · exfalso
      by_cases hb : a ∈ before
      · rw [h.removed a hb he] at ha
        cases ha
      · rw [h.agents a hb he] at ha
        exact hb ((hs a).mp ha)
  · exact h.present a

/-- There is a normal form with two disjoint, garbage-free copies in exactly
one interaction per input node. -/
theorem copy_finishes (t : Tree) :
    ∃ G ns₀ ns₁, Steps eagerTable (copyNet t) t.size G ∧ Normal eagerTable G ∧
      Region G (.free 0) t ns₀ ∧ Region G (.free 1) t ns₁ ∧
      (ns₀ ++ ns₁).Nodup ∧
      (∀ a, (G.agents a).isSome ↔ a ∈ ns₀ ++ ns₁) ∧
      G.interface = 2 ∧ G.loops = 0 := by
  obtain ⟨hr, hn⟩ := copyNet_region t
  obtain ⟨G, ns₀, ns₁, hs, h₀, h₁, hnd, hc⟩ := copy_local
    (copyNet t) (.base 0) t (ofTreeNames t 1) (.free 0) (.free 1)
    (copyNet_wf t) rfl hr hn (by decide)
    (copyNet_edge t (by simp [copyLinks]))
    (copyNet_edge t (by simp [copyLinks]))
    (by intro a _; simp [Port.owner])
  have support := change_support hc (copyNet_agents t)
  have normal : Normal eagerTable G := by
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
  exact ⟨G, ns₀, ns₁, by simpa [treeSize_eq_size] using hs, normal,
    h₀, h₁, hnd, support, hc.interface, hc.loops⟩

/-- A reference finishing witness, used only to enumerate intrinsic events. -/
noncomputable def copyFinishing (t : Tree) : Finishing eagerTable (copyNet t) :=
  Classical.choice (by
    obtain ⟨G, _, _, hs, hn, _⟩ := copy_finishes t
    obtain ⟨es, hr, _⟩ := label_run hs
    exact ⟨⟨es, G, hr, hn⟩⟩)

/-- Every finishing witness has exactly `Tree.size t` intrinsic events. -/
theorem copy_work (t : Tree) (c : Finishing eagerTable (copyNet t)) :
    c.work eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) = t.size := by
  obtain ⟨G, _, _, hs, hn, _⟩ := copy_finishes t
  exact c.work_eq_steps eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) hs hn

end TreeCalculus.Ix.Event.Copy
