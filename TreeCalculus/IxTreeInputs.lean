/-
# The two input regions of a compiled application

**`compile_regions`** locates disjoint constructor regions for both inputs of
`compile f x`. **`compile_agents`** accounts for exactly the application cell
and these regions. `compile_application` and `compile_result_wire` expose the
initial application and result connection. These lemmas discharge the initial
configuration side conditions of context-general application simulation.

Not proved here. No reduction run is constructed. These are certificates of
the initial graph, not eager evaluation soundness.
-/
import TreeCalculus.IxTreeReadback

namespace TreeCalculus.Ix.TC

theorem baseStore_cons_tail {ks : List Kind} {i : Nat} {a : Name} {k c : Kind}
    (h : baseStore ks (i + 1) a = some k) : baseStore (c :: ks) i a = some k := by
  have he : a ≠ .base i := by
    intro he
    obtain ⟨j, hj, hl, _⟩ := baseStore_bound h
    rw [he] at hj
    simp only [Name.base.injEq] at hj
    omega
  simpa [baseStore, he] using h

theorem ofTreeNames_nodup (t : Tree) (i : Nat) : (ofTreeNames t i).Nodup :=
  List.Pairwise.map Name.base (fun _ _ hne he => hne (Name.base.inj he)) List.nodup_range'

theorem ofTreeNames_bound {t : Tree} {i : Nat} {a : Name} (h : a ∈ ofTreeNames t i) :
    ∃ j, a = .base j ∧ i ≤ j ∧ j < i + (ofTree t).kinds.length := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, rfl, (List.mem_range'_1.mp hj).1, (List.mem_range'_1.mp hj).2⟩

theorem Code.net_edge (c : Code) {p q : Port} (h : (p, q) ∈ c.links 0 (.free 0)) :
    c.net.wire p = some q := by
  apply wireOf_edge _ h
  apply (c.links_ports 0 (.free 0)).nodup_iff.mpr
  refine List.nodup_cons.mpr ⟨?_, basePorts_nodup _ _⟩
  intro hf
  obtain ⟨j, he, _, _⟩ := basePorts_owner hf
  cases he

/-- The application cell always has base name zero. -/
theorem compile_application (f x : Tree) : (compile f x).agents (.base 0) = some .A := by
  rfl

/-- Free zero faces the application's result auxiliary port. -/
theorem compile_result_wire (f x : Tree) :
    (compile f x).wire (.free 0) = some (.auxiliary (.base 0) 1) := by
  apply Code.net_edge
  simp [Code.links]

theorem compile_name_list (f x : Tree) :
    (.base 0 :: (ofTreeNames f 1 ++
      ofTreeNames x (1 + (ofTree f).kinds.length))) =
      (List.range' 0 (Code.app (ofTree f) (ofTree x)).kinds.length).map Name.base := by
  simp only [Code.kinds, List.length_cons, List.length_append, List.range'_succ, List.map_cons]
  change .base 0 ::
    ((List.range' 1 (ofTree f).kinds.length).map Name.base ++
      (List.range' (1 + (ofTree f).kinds.length) (ofTree x).kinds.length).map Name.base) =
    .base 0 :: (List.range' 1 ((ofTree f).kinds.length + (ofTree x).kinds.length)).map Name.base
  rw [← List.map_append, List.range'_append_1]

/-- Both constructor input regions exist, and their combined names with the
application cell are distinct. -/
theorem compile_regions (f x : Tree) :
    Region (compile f x) (.principal (.base 0)) f (ofTreeNames f 1) ∧
    Region (compile f x) (.auxiliary (.base 0) 0) x
      (ofTreeNames x (1 + (ofTree f).kinds.length)) ∧
    (.base 0 :: (ofTreeNames f 1 ++
      ofTreeNames x (1 + (ofTree f).kinds.length))).Nodup := by
  have hf : RegionShape (compile f x) (.principal (.base 0)) f (ofTreeNames f 1) := by
    apply ofTree_regionShape
    · intro a k ha
      exact baseStore_cons_tail (baseStore_append_left ha)
    · intro p q hpq
      apply Code.net_edge
      simp only [Code.links, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl hpq)
  have hx : RegionShape (compile f x) (.auxiliary (.base 0) 0) x
      (ofTreeNames x (1 + (ofTree f).kinds.length)) := by
    apply ofTree_regionShape
    · intro a k ha
      exact baseStore_cons_tail (baseStore_append_right ha)
    · intro p q hpq
      apply Code.net_edge
      simp only [Code.links, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr hpq)
  refine ⟨⟨hf, ofTreeNames_nodup _ _, ?_⟩,
    ⟨hx, ofTreeNames_nodup _ _, ?_⟩, ?_⟩
  · intro a ha he
    obtain ⟨j, rfl, hl, _⟩ := ofTreeNames_bound ha
    simp only [Port.owner, Option.some.injEq, Name.base.injEq] at he
    omega
  · intro a ha he
    obtain ⟨j, rfl, hl, _⟩ := ofTreeNames_bound ha
    simp only [Port.owner, Option.some.injEq, Name.base.injEq] at he
    omega
  · rw [compile_name_list]
    exact List.Pairwise.map Name.base (fun _ _ hne he => hne (Name.base.inj he)) List.nodup_range'

/-- No agents occur outside the application cell and the two input regions. -/
theorem compile_agents (f x : Tree) (a : Name) :
    ((compile f x).agents a).isSome ↔
      a ∈ .base 0 :: (ofTreeNames f 1 ++
        ofTreeNames x (1 + (ofTree f).kinds.length)) := by
  rw [compile_name_list]
  exact baseStore_support _ _ _

end TreeCalculus.Ix.TC
