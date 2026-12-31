/-
# Finite rule graphs and their components

RHS cells and boundary slots are vertices; each link is an undirected edge.
Portless scalar loops are excluded. `components` counts union-find roots.
**`sameComponent_iff`** identifies computed labels with undirected paths.
**`edges_add_components_ge_vertices`** is the finite graph inequality used
by the footprint law. `Connected` means exactly one component; thus the empty
RHS has zero components, an explicit convention distinct from [Sal18]'s
vacuously connected empty equation multiset. For nonempty graphs, a split
into name-disjoint parts is a partition with no path across its two parts.

Not proved here. The equivalence with Salikhmetov's textual equation syntax
is not formalized; internal scalar loops are not vertices or edges.
-/
import TreeCalculus.IxTable

namespace TreeCalculus.Ix.Rev

/-- A union-find state with direct representative lookup. -/
structure Forest where
  label : Nat → Nat
  roots : List Nat

/-- Merge two classes, deleting at most one root. -/
def Forest.join (f : Forest) (a b : Nat) : Forest :=
  if f.label a = f.label b then f else
  { label := fun x => if f.label x = f.label b then f.label a else f.label x
    roots := f.roots.erase (f.label b) }

/-- Process links from right to left, starting with isolated vertices. -/
def forest (n : Nat) : List (Nat × Nat) → Forest
  | [] => ⟨id, List.range n⟩
  | (a, b) :: es => (forest n es).join a b

/-- Undirected paths, including paths of length zero. -/
inductive Reach (es : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (x) : Reach es x x
  | edge {a b} : (a, b) ∈ es → Reach es a b
  | symm {a b} : Reach es a b → Reach es b a
  | trans {a b c} : Reach es a b → Reach es b c → Reach es a c

/-- Paths survive the addition of edges. -/
theorem Reach.mono {es ds : List (Nat × Nat)} (h : ∀ e ∈ es, e ∈ ds)
    {a b : Nat} (p : Reach es a b) : Reach ds a b := by
  induction p with
  | refl x => exact .refl x
  | edge he => exact .edge (h _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem join_preserves (f : Forest) (a b x y : Nat)
    (h : f.label x = f.label y) : (f.join a b).label x = (f.join a b).label y := by
  unfold Forest.join
  split
  · exact h
  · simp only
    rw [h]

private theorem join_joins (f : Forest) (a b : Nat) :
    (f.join a b).label a = (f.join a b).label b := by
  unfold Forest.join
  split
  · assumption
  · simp_all

private theorem forest_edges (n : Nat) (es : List (Nat × Nat)) :
    ∀ e ∈ es, (forest n es).label e.1 = (forest n es).label e.2 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact join_joins _ _ _
    · exact join_preserves _ _ _ _ _ (ih d hd)

private theorem forest_sound (n : Nat) (es : List (Nat × Nat)) (x : Nat) :
    Reach es ((forest n es).label x) x := by
  induction es generalizing x with
  | nil => exact .refl x
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    have lift {u v : Nat} (h : Reach es u v) : Reach ((a, b) :: es) u v :=
      h.mono (fun _ he => List.mem_cons_of_mem _ he)
    have ha := lift (ih a)
    have hb := lift (ih b)
    have hx := lift (ih x)
    simp only [forest, Forest.join]
    split
    · exact hx
    · simp only
      split
      · rename_i he
        exact ha.trans ((Reach.edge (by simp)).trans (hb.symm.trans (he ▸ hx)))
      · exact hx

/-- **Computed connectivity is exactly undirected path connectivity.** -/
theorem sameComponent_iff (n : Nat) (es : List (Nat × Nat)) (a b : Nat) :
    (forest n es).label a = (forest n es).label b ↔ Reach es a b := by
  constructor
  · intro h
    exact (forest_sound n es a).symm.trans (h ▸ forest_sound n es b)
  · intro h
    induction h with
    | refl => rfl
    | edge he => exact forest_edges n es _ he
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh

/-- A merge decreases the component counter by at most one. -/
theorem Forest.join_count (f : Forest) (a b : Nat) :
    f.roots.length ≤ (f.join a b).roots.length + 1 := by
  unfold Forest.join
  split
  · omega
  · have h := List.le_length_erase (a := f.label b) (l := f.roots)
    simp only
    omega

/-- **Edges plus components are at least vertices**, by the spanning-forest
argument that each edge can eliminate at most one root. -/
theorem graph_edge_bound (n : Nat) (es : List (Nat × Nat)) :
    n ≤ es.length + (forest n es).roots.length := by
  induction es with
  | nil => simp [forest]
  | cons e es ih =>
    have h := (forest n es).join_count e.1 e.2
    simp only [forest, List.length_cons]
    omega

/-- Roots enumerate the equivalence classes on the declared finite vertices. -/
structure Forest.Good (n : Nat) (f : Forest) : Prop where
  nodup : f.roots.Nodup
  cover : ∀ x, x < n → f.label x ∈ f.roots
  fixed : ∀ q ∈ f.roots, q < n ∧ f.label q = q

private theorem join_good {n : Nat} {f : Forest} (h : f.Good n)
    {a b : Nat} (ha : a < n) (_hb : b < n) : (f.join a b).Good n := by
  unfold Forest.join
  split
  · exact h
  · rename_i hab
    constructor
    · exact List.Nodup.erase _ h.nodup
    · intro x hx
      simp only
      split
      · exact (List.mem_erase_of_ne hab).2 (h.cover a ha)
      · rename_i hxb
        exact (List.mem_erase_of_ne hxb).2 (h.cover x hx)
    · intro q hq
      have hm := (List.Nodup.mem_erase_iff h.nodup).1 hq
      have hf := h.fixed q hm.2
      exact ⟨hf.1, by simp [hf.2, hm.1]⟩

/-- **The computed roots are distinct representatives of precisely the
connected classes on the declared vertices.** -/
theorem forest_good (n : Nat) (es : List (Nat × Nat))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (forest n es).Good n := by
  induction es with
  | nil =>
    exact ⟨List.nodup_range, fun x hx => List.mem_range.mpr hx,
      fun q hq => ⟨List.mem_range.mp hq, rfl⟩⟩
  | cons e es ih =>
    have he := h e (by simp)
    exact join_good (ih (fun d hd => h d (by simp [hd]))) he.1 he.2

/-- Each vertex has exactly one listed representative, characterized by paths. -/
theorem root_characterization (n : Nat) (es : List (Nat × Nat))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {x q : Nat} (_hx : x < n)
    (hq : q ∈ (forest n es).roots) :
    Reach es x q ↔ (forest n es).label x = q := by
  have hf := forest_good n es h
  rw [← sameComponent_iff, (hf.fixed q hq).2]

/-- A nonempty finite graph is connected exactly when every pair of
vertices can be joined by an undirected path. -/
theorem graph_connected_iff (n : Nat) (es : List (Nat × Nat))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : 0 < n) :
    (forest n es).roots.length = 1 ↔
      ∀ a, a < n → ∀ b, b < n → Reach es a b := by
  have hf := forest_good n es he
  constructor
  · intro hc a ha b hb
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hc
    have hla := hf.cover a ha
    have hlb := hf.cover b hb
    rw [hq] at hla hlb
    have ea : (forest n es).label a = q := by simpa using hla
    have eb : (forest n es).label b = q := by simpa using hlb
    exact (sameComponent_iff n es a b).mp (ea.trans eb.symm)
  · intro hc
    cases hroots : (forest n es).roots with
    | nil =>
      have hzero := hf.cover 0 hn
      rw [hroots] at hzero
      cases hzero
    | cons q qs =>
      have hq : q ∈ (forest n es).roots := by simp [hroots]
      have hfixq := hf.fixed q hq
      have hempty : qs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        have hr' : r ∈ (forest n es).roots := by simp [hroots, hr]
        have hfixr := hf.fixed r hr'
        have hqr := (sameComponent_iff n es q r).mpr (hc q hfixq.1 r hfixr.1)
        rw [hfixq.2, hfixr.2] at hqr
        have hnd := hf.nodup
        rw [hroots] at hnd
        exact (List.nodup_cons.mp hnd).1 (hqr ▸ hr)
      simp [hempty]

/-- A name-disjoint graph split: a two-colouring with both colours present
and no edge crossing the partition. -/
def Split (n : Nat) (es : List (Nat × Nat)) : Prop :=
  ∃ cut : Nat → Bool, (∃ a, a < n ∧ ∃ b, b < n ∧ cut a ≠ cut b) ∧
    ∀ e ∈ es, cut e.1 = cut e.2

private theorem Reach.cut {es : List (Nat × Nat)} {cut : Nat → Bool}
    (hc : ∀ e ∈ es, cut e.1 = cut e.2) {a b : Nat} (h : Reach es a b) :
    cut a = cut b := by
  induction h with
  | refl => rfl
  | edge he => exact hc _ he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- **Disconnectedness is precisely a split into nonempty name-disjoint
parts**, expressed in graph language rather than the textual calculus. -/
theorem graph_split_iff (n : Nat) (es : List (Nat × Nat))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hn : 0 < n) :
    Split n es ↔ (forest n es).roots.length ≠ 1 := by
  classical
  constructor
  · rintro ⟨cut, ⟨a, ha, b, hb, hab⟩, hc⟩ hconn
    exact hab ((graph_connected_iff n es he hn).mp hconn a ha b hb |>.cut hc)
  · intro hconn
    have hnot : ¬ ∀ a, a < n → ∀ b, b < n → Reach es a b :=
      fun h => hconn ((graph_connected_iff n es he hn).mpr h)
    have hex : ∃ a, a < n ∧ ∃ b, b < n ∧ ¬ Reach es a b := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      intro a ha b hb
      apply Classical.byContradiction
      intro hp
      exact hnone ⟨a, ha, b, hb, hp⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    have hl : (forest n es).label b ≠ (forest n es).label a := by
      intro h
      exact hab ((sameComponent_iff n es a b).mp h.symm)
    refine ⟨fun x => decide ((forest n es).label x = (forest n es).label a), ?_, ?_⟩
    · exact ⟨a, ha, b, hb, by simp [hl]⟩
    · intro e hed
      exact congrArg (fun v => decide (v = (forest n es).label a))
        (forest_edges n es e hed)

/-- Number of vertices: one per cell and one per boundary slot. -/
def vertices {S : Signature} (r : Rule S) : Nat :=
  r.rhs.kinds.length + S.arity r.left + S.arity r.right

/-- Cell vertices precede boundary vertices; port numbers are forgotten. -/
def vertex {S : Signature} (r : Rule S) : RPort → Nat
  | .cell k _ => k
  | .boundary i => r.rhs.kinds.length + i

/-- RHS links induce edges; scalar loops do not contribute. -/
def edges {S : Signature} (r : Rule S) : List (Nat × Nat) :=
  r.rhs.links.map (fun e => (vertex r e.1, vertex r e.2))

/-- Number of connected components, including isolated declared cells. -/
def components {S : Signature} (r : Rule S) : Nat :=
  (forest (vertices r) (edges r)).roots.length

/-- A nonempty connected rule graph. See the empty-RHS convention above. -/
def Connected {S : Signature} (r : Rule S) : Prop := components r = 1

instance {S : Signature} (r : Rule S) : Decidable (Connected r) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The rule graph edge bound**, independent of port well-formedness. -/
theorem edges_add_components_ge_vertices {S : Signature} (r : Rule S) :
    vertices r ≤ r.rhs.links.length + components r := by
  simpa [components, edges] using graph_edge_bound (vertices r) (edges r)

private theorem ends_left {P : Type} {es : List (P × P)} {e : P × P}
    (h : e ∈ es) : e.1 ∈ wireEnds es := by
  induction es with
  | nil => cases h
  | cons d es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [wireEnds]
    · simp [wireEnds, ih h]

private theorem ends_right {P : Type} {es : List (P × P)} {e : P × P}
    (h : e ∈ es) : e.2 ∈ wireEnds es := by
  induction es with
  | nil => cases h
  | cons d es ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [wireEnds]
    · simp [wireEnds, ih h]

/-- Valid ports denote declared graph vertices. -/
theorem vertex_lt {S : Signature} {r : Rule S} {p : RPort}
    (h : p ∈ r.ports) : vertex r p < vertices r := by
  cases p with
  | boundary i =>
    have hi : i < S.arity r.left + S.arity r.right := by
      simp only [Rule.ports, List.mem_append, List.mem_map, List.mem_range,
        RPort.boundary.injEq, exists_eq_right, List.mem_flatMap] at h
      rcases h with hi | ⟨k, hk, hp⟩
      · exact hi
      · cases he : r.rhs.kinds[k]? <;> simp [he] at hp
    simp only [vertex, vertices]
    omega
  | cell k j =>
    simp only [Rule.ports, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at h
    rcases h with ⟨i, hi, he⟩ | ⟨i, hi, hp⟩
    · cases he
    · cases he : r.rhs.kinds[i]? with
      | none => simp [he] at hp
      | some t =>
        obtain ⟨u, hu, heu⟩ := List.mem_map.mp (show RPort.cell k j ∈
          (List.range (S.arity t + 1)).map (RPort.cell i) by simpa [he] using hp)
        have hik := (RPort.cell.inj heu).1
        simp only [vertex, vertices]
        omega

/-- A checked rule's root list counts genuine path components. -/
theorem rule_forest_good {S : Signature} {r : Rule S} (h : r.WellFormed) :
    (forest (vertices r) (edges r)).Good (vertices r) := by
  apply forest_good
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact ⟨vertex_lt (h.2.1 _ (ends_left hp)),
    vertex_lt (h.2.1 _ (ends_right hp))⟩

/-- Exact computed component counts in the order of `combTable`. -/
theorem comb_components :
    combTable.map components = [2, 2, 0, 1, 2, 2] := by decide

end TreeCalculus.Ix.Rev
