/-
# Independence of interface-elimination order

**`Wire.compose_perm`** proves that permuting a linear covered list of socket
joins preserves the resulting wire function and scalar loop count. Direct
wires between distinct joins are permitted. The proof uses adjacent swaps and
the full interchange theorem of `IxWireOrder`.
**`fire_order_independent`** lifts this to equality of the actual named net
when only the enumeration of one firing's interface is changed.

Not proved here. Identifying two successive net firings with one common
socket composition is done in `IxCommutation`, using `IxDoubleProjection`.
That comparison lifts this wire algebra to commutation of different pairs.
-/
import TreeCalculus.IxInvariant
import TreeCalculus.IxWireOrder

namespace TreeCalculus.Ix

private theorem wireEnds_flatMap {P : Type} (xs : List (P × P)) :
    wireEnds xs = xs.flatMap (fun e => [e.1, e.2]) := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e; simp [wireEnds, ih]

/-- A permutation of join entries preserves the multiset of their sockets. -/
theorem wireEnds_perm {P : Type} {xs ys : List (P × P)} (h : xs.Perm ys) :
    (wireEnds xs).Perm (wireEnds ys) := by
  rw [wireEnds_flatMap, wireEnds_flatMap]
  exact List.Perm.flatMap_right _ h

/-- **Elimination order is irrelevant, including all closed-loop scalars.**
Only linearity and initial coverage of the finite interface are required. -/
theorem Wire.compose_perm {P : Type} [DecidableEq P] {w : Wire P} (hw : Wire.Valid w)
    {xs ys : List (P × P)} (hp : xs.Perm ys) (hd : (wireEnds xs).Nodup)
    (hc : ∀ p ∈ wireEnds xs, (w p).isSome) : Wire.compose w xs = Wire.compose w ys := by
  induction hp generalizing w with
  | nil => rfl
  | @cons e xs ys hp ih =>
    rcases e with ⟨x, y⟩
    have hd' : x ≠ y ∧ x ∉ wireEnds xs ∧ y ∉ wireEnds xs ∧ (wireEnds xs).Nodup := by
      simpa only [wireEnds, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hd
    have hx := hc x (by simp [wireEnds])
    have hy := hc y (by simp [wireEnds])
    have hc' : ∀ z ∈ wireEnds xs, ((Wire.glue w x y).1 z).isSome := by
      intro z hz
      exact (Wire.glue_support hw hd'.1 hx hy z).mpr
        ⟨hc z (by simp [wireEnds, hz]),
          (fun e => hd'.2.1 (e ▸ hz)), (fun e => hd'.2.2.1 (e ▸ hz))⟩
    have he := ih (Wire.glue_valid hw x y) hd'.2.2.2 hc'
    simp only [Wire.compose]
    rw [he]
  | swap e f xs =>
    rcases e with ⟨x, y⟩
    rcases f with ⟨u, v⟩
    have hu : u ∉ v :: x :: y :: wireEnds xs := (List.nodup_cons.mp hd).1
    have hdv := (List.nodup_cons.mp (List.nodup_cons.mp hd).2)
    have hv : v ∉ x :: y :: wireEnds xs := hdv.1
    have hdx := List.nodup_cons.mp hdv.2
    have hx : x ∉ y :: wireEnds xs := hdx.1
    have huv : u ≠ v := by intro e; exact hu (by simp [e])
    have hux : u ≠ x := by intro e; exact hu (by simp [e])
    have huy : u ≠ y := by intro e; exact hu (by simp [e])
    have hvx : v ≠ x := by intro e; exact hv (by simp [e])
    have hvy : v ≠ y := by intro e; exact hv (by simp [e])
    have hxy : x ≠ y := by intro e; exact hx (by simp [e])
    have he := Wire.doubleGlue_interchange hw huv hxy hux huy hvx hvy
      (hc u (by simp [wireEnds])) (hc v (by simp [wireEnds]))
      (hc x (by simp [wireEnds])) (hc y (by simp [wireEnds]))
    have he' : Wire.compose w [(u, v), (x, y)] = Wire.compose w [(x, y), (u, v)] := by
      simpa [Wire.compose, Wire.doubleGlue] using he
    change Wire.compose w ([(u, v), (x, y)] ++ xs) =
      Wire.compose w ([(x, y), (u, v)] ++ xs)
    rw [Wire.compose_append, Wire.compose_append, he']
  | @trans xs ys zs hxy hyz ihxy ihyz =>
    have he := wireEnds_perm hxy
    exact (ihxy hw hd hc).trans (ihyz hw (he.nodup hd)
      (fun p hp => hc p (he.mem_iff.mpr hp)))

/-- The same firing algorithm with a supplied order of socket eliminations.
The actual `fire` uses `r.joins a b`; this definition permits stating its
independence of that finite enumeration without quotienting nets. -/
def fireWithOrder {S : Signature} (N : Net S) (r : Rule S) (a b : Name)
    (joins : List (Socket × Socket)) : Net S :=
  let glued := Wire.compose (initialWire N r a b) joins
  { agents := (fire N r a b).agents
    wire := fun p =>
      if p.owner = some a ∨ p.owner = some b then none else
      match glued.1 (.port p) with
      | some (.port q) => some q
      | _ => none
    interface := N.interface
    loops := N.loops + r.rhs.loops + glued.2 }

/-- **Changing only the interface enumeration gives exactly the same net**,
including canonical names, wiring, and all closed-loop scalars. -/
theorem fire_order_independent {S : Signature} {N : Net S} (h : WF N)
    {r : Rule S} (hr : r.WellFormed) {a b : Name}
    (ha : N.agents a = some r.left) (hb : N.agents b = some r.right)
    (hab : a ≠ b) {joins : List (Socket × Socket)} (hp : (r.joins a b).Perm joins) :
    fireWithOrder N r a b joins = fire N r a b := by
  have he := Wire.compose_perm (initialWire_valid h hr (by simp [ha])) hp
    (r.joins_linear hab) (initialWire_join_covered h hr ha hb)
  apply Net.ext'
  · intro n; rfl
  · intro p; simp only [fireWithOrder, fire, he] <;> rfl
  · rfl
  · simp only [fireWithOrder, fire, he] <;> rfl

end TreeCalculus.Ix
