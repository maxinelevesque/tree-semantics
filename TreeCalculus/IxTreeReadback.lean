/-
# Readback certificates for compiled constructor regions

**`ofTree_regionShape`** constructs a region certificate inside any net whose
agent store and wires contain the compiled value region. **`ofTree_net_region`**
gives a distinct, externally attached certificate for a standalone value.
**`ofTree_net_readback`** proves that compiling a value and reading its free
output returns that value. `ofTree_net_agents` accounts for every agent.

Not proved here. This round trip concerns constructor values, not application
evaluation. Copy, erase, and application simulations are in `IxTreeCopyAll`,
`IxTreeEraseAll`, and `IxTreeApplication`.
-/
import TreeCalculus.IxTreeRegion

namespace TreeCalculus.Ix.TC

theorem baseStore_append_left {ks ls : List Kind} {i : Nat} {a : Name} {k : Kind}
    (h : baseStore ks i a = some k) : baseStore (ks ++ ls) i a = some k := by
  induction ks generalizing i with
  | nil => cases h
  | cons c cs ih =>
    by_cases he : a = .base i
    · simpa [baseStore, he] using h
    · simp only [List.cons_append, baseStore, ite_eq_right he] at h ⊢
      exact ih h

theorem baseStore_append_right {ks ls : List Kind} {i : Nat} {a : Name} {k : Kind}
    (h : baseStore ls (i + ks.length) a = some k) : baseStore (ks ++ ls) i a = some k := by
  induction ks generalizing i with
  | nil => simpa using h
  | cons c cs ih =>
    have he : a ≠ .base i := by
      intro he
      obtain ⟨j, hj, hl, _⟩ := baseStore_bound h
      rw [he] at hj
      simp only [Name.base.injEq] at hj
      simp only [List.length_cons] at hl
      omega
    simp only [List.cons_append, baseStore, ite_eq_right he]
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem wireEnds_left_mem {p q : Port} {links : List (Port × Port)}
    (h : (p, q) ∈ links) : p ∈ wireEnds links := by
  induction links with
  | nil => cases h
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    rcases List.mem_cons.mp h with he | ht
    · cases he; simp [wireEnds]
    · simp only [wireEnds, List.mem_cons]
      exact Or.inr (Or.inr (ih ht))

theorem wireOf_edge {p q : Port} {links : List (Port × Port)}
    (hn : (wireEnds links).Nodup) (h : (p, q) ∈ links) : wireOf links p = some q := by
  induction links with
  | nil => cases h
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp only [wireEnds, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases List.mem_cons.mp h with he | ht
    · cases he; simp [wireOf]
    · have hpa : p ≠ a := fun he => hn.1.2 (he ▸ wireEnds_left_mem ht)
      have hpb : p ≠ b := fun he => hn.2.1 (he ▸ wireEnds_left_mem ht)
      simpa [wireOf, hpa, hpb] using ih hn.2.2 ht

/-- The exact preorder names of the cells in a compiled constructor region. -/
def ofTreeNames (t : Tree) (i : Nat) : List Name :=
  (List.range' i (ofTree t).kinds.length).map Name.base

/-- Build a constructor region in an arbitrary context from its store and edges. -/
theorem ofTree_regionShape (t : Tree) (i : Nat) (q : Port) (N : Net treeSig)
    (hs : ∀ a k, baseStore (ofTree t).kinds i a = some k → N.agents a = some k)
    (hw : ∀ p r, (p, r) ∈ ofTreeLinks t i q → N.wire p = some r) :
    RegionShape N q t (ofTreeNames t i) := by
  induction t generalizing i q with
  | leaf =>
    have hp := hw q (.principal (.base i)) (by simp [ofTreeLinks, ofTree, Code.links])
    have hk := hs (.base i) .L (by simp [ofTree, Code.kinds, baseStore])
    simpa [ofTreeNames, ofTree, Code.kinds, List.range'_succ] using RegionShape.leaf hp hk
  | stem t ih =>
    have hp := hw q (.principal (.base i)) (by simp [ofTreeLinks, ofTree, Code.links])
    have hk := hs (.base i) .S (by simp [ofTree, Code.kinds, baseStore])
    have ht := ih (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (by
        have he : a ≠ .base i := by
          intro he
          obtain ⟨j, hj, hl, _⟩ := baseStore_bound ha
          rw [he] at hj
          simp only [Name.base.injEq] at hj
          omega
        simpa [ofTree, Code.kinds, baseStore, he] using ha))
      (fun p r hpr => hw p r (by simpa [ofTreeLinks, ofTree, Code.links] using Or.inr hpr))
    simpa [ofTreeNames, ofTree, Code.kinds, List.range'_succ] using RegionShape.stem hp hk ht
  | fork t u iht ihu =>
    have hp := hw q (.principal (.base i)) (by simp [ofTreeLinks, ofTree, Code.links])
    have hk := hs (.base i) .F (by simp [ofTree, Code.kinds, baseStore])
    have storeTail : ∀ a k,
        baseStore ((ofTree t).kinds ++ (ofTree u).kinds) (i + 1) a = some k →
        N.agents a = some k := by
      intro a k ha
      apply hs a k
      have he : a ≠ .base i := by
        intro he
        obtain ⟨j, hj, hl, _⟩ := baseStore_bound ha
        rw [he] at hj
        simp only [Name.base.injEq] at hj
        omega
      simpa [ofTree, Code.kinds, baseStore, he] using ha
    have ht := iht (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => storeTail a k (baseStore_append_left ha))
      (fun p r hpr => hw p r (by
        simp only [ofTreeLinks, ofTree, Code.links, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hpr)))
    have hu := ihu (i + 1 + (ofTree t).kinds.length) (.auxiliary (.base i) 1)
      (fun a k ha => storeTail a k (baseStore_append_right ha))
      (fun p r hpr => hw p r (by
        simp only [ofTreeLinks, ofTree, Code.links, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr hpr)))
    simpa [ofTreeNames, ofTree, Code.kinds, List.range'_succ, List.range'_append_1,
      ← List.map_append] using RegionShape.fork hp hk ht hu

/-- The standalone constructor compilation has a linear region at its output. -/
theorem ofTree_net_region (t : Tree) :
    Region (ofTree t).net (.free 0) t (ofTreeNames t 0) := by
  refine ⟨ofTree_regionShape t 0 (.free 0) (ofTree t).net ?_ ?_, ?_, ?_⟩
  · intro a k h
    exact h
  · intro p q hpq
    apply wireOf_edge _ hpq
    apply ((ofTree t).links_ports 0 (.free 0)).nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, basePorts_nodup _ _⟩
    intro hf
    obtain ⟨j, he, _, _⟩ := basePorts_owner hf
    cases he
  · exact List.Pairwise.map Name.base
      (fun _ _ hne he => hne (Name.base.inj he)) List.nodup_range'
  · intro a _
    simp [Port.owner]

/-- Constructor compilation followed by structural readback is the identity. -/
theorem ofTree_net_readback (t : Tree) (fuel : Nat) (hf : treeDepth t < fuel) :
    readback (ofTree t).net fuel (.free 0) = some t :=
  (ofTree_net_region t).shape.readback fuel hf

/-- A standalone constructor net has exactly its region's agents. -/
theorem ofTree_net_agents (t : Tree) (a : Name) :
    ((ofTree t).net.agents a).isSome ↔ a ∈ ofTreeNames t 0 :=
  baseStore_support _ _ _

end TreeCalculus.Ix.TC
