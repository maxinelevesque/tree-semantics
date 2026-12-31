/-
# Zya's rule-local footprint inequality

`deltaPhi` is the sum of auxiliary arities minus one on new cells, less
that sum on the consumed pair, with subtraction in `Int`. **`footprint_bound`**
proves Delta Phi is at least minus twice (components minus one), for every
well-formed rule. **`connected_nondecreasing`** specializes it to a connected
rule. The proof counts the perfectly matched ports and uses the finite
spanning-forest inequality from `IxRevGraph`. This is Zya's [disp] footprint
law, as recorded in `docs/interaction-nets/disp-ic.md` section 3.6.

Not proved here. A footprint on whole function-store nets and its step/run
ledger are not provided here. The further [disp] phrase "footprint >= steps
+ half the shrinkage" needs a specified residual/history representation;
section 3.6 does not define its footprint or shrinkage. It is not asserted
as a theorem about `deltaPhi` alone.
-/
import TreeCalculus.IxRevGraph

namespace TreeCalculus.Ix.Rev

/-- Sum of auxiliary arities on a finite list of cells. -/
def auxSum {S : Signature} (ks : List S.Kind) : Nat := (ks.map S.arity).sum

/-- Signed footprint of a finite list of cell kinds. -/
def kindPhi {S : Signature} (ks : List S.Kind) : Int :=
  (auxSum ks : Int) - (ks.length : Int)

/-- Per-interaction change in the signed footprint, not a history size. -/
def deltaPhi {S : Signature} (r : Rule S) : Int :=
  kindPhi r.rhs.kinds - ((S.arity r.left : Int) - 1) -
    ((S.arity r.right : Int) - 1)

private theorem indexed_sum {A : Type} (xs : List A) (f : A → Nat) :
    ((List.range xs.length).map (fun k => ((xs[k]?).map f).getD 0)).sum =
      (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.range_succ_eq_map, List.map_map, Function.comp_def] using congrArg (fun z => f x + z) ih

private theorem indexed_ports_nodup {S : Signature} (ks : List S.Kind) :
    ((List.range ks.length).flatMap (fun k => match ks[k]? with
      | none => []
      | some a => (List.range (S.arity a + 1)).map (RPort.cell k))).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k hk
    cases he : ks[k]? with
    | none => simp
    | some a =>
      apply List.Pairwise.map _ _ List.nodup_range
      intro i j hij heq
      exact hij (RPort.cell.inj heq).2
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j hij x hx y hy heq
    cases hi : ks[i]? <;> simp only [hi] at hx
    · cases hx
    · cases hj : ks[j]? <;> simp only [hj] at hy
      · cases hy
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact hij (RPort.cell.inj heq).1

/-- The substrate's port enumeration contains no duplicates. -/
theorem ports_nodup {S : Signature} (r : Rule S) : r.ports.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, indexed_ports_nodup r.rhs.kinds, ?_⟩
  · apply List.Pairwise.map _ _ List.nodup_range
    intro i j hij heq
    exact hij (RPort.boundary.inj heq)
  · intro p hp q hq heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    cases he : r.rhs.kinds[k]? <;> simp only [he] at hq
    · cases hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      cases heq

/-- Exact number of endpoints in a link list. -/
theorem ends_length {P : Type} (es : List (P × P)) :
    (wireEnds es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [wireEnds, List.length_cons]; omega

/-- Exact principal-plus-auxiliary port count of a list of cells. -/
theorem cell_port_count {S : Signature} (ks : List S.Kind) :
    (ks.map (fun a => S.arity a + 1)).sum = auxSum ks + ks.length := by
  induction ks with
  | nil => rfl
  | cons a ks ih => simp only [auxSum, List.map_cons, List.sum_cons, List.length_cons] at *; omega

/-- The declared boundary plus all cell ports have this total length. -/
theorem ports_length {S : Signature} (r : Rule S) :
    r.ports.length = S.arity r.left + S.arity r.right +
      auxSum r.rhs.kinds + r.rhs.kinds.length := by
  have hs := indexed_sum r.rhs.kinds (fun a => S.arity a + 1)
  have he : ((List.range r.rhs.kinds.length).map (fun k =>
      (match r.rhs.kinds[k]? with
       | none => ([] : List RPort)
       | some a => (List.range (S.arity a + 1)).map (RPort.cell k)).length)).sum =
      (r.rhs.kinds.map (fun a => S.arity a + 1)).sum := by
    apply Eq.trans ?_ hs
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    cases r.rhs.kinds[k]? <;> simp
  have hh : r.ports.length = S.arity r.left + S.arity r.right +
      (r.rhs.kinds.map (fun a => S.arity a + 1)).sum := by
    calc
      r.ports.length = S.arity r.left + S.arity r.right +
          ((List.range r.rhs.kinds.length).map (fun k =>
            (match r.rhs.kinds[k]? with
             | none => ([] : List RPort)
             | some a => (List.range (S.arity a + 1)).map (RPort.cell k)).length)).sum := by
        simp only [Rule.ports, List.length_append, List.length_map,
          List.length_range, List.length_flatMap]
        -- In the one-file standalone build `simp only` already closes this goal.
        all_goals
          apply congrArg (fun z : Nat => S.arity r.left + S.arity r.right + z)
          apply congrArg List.sum
          apply List.map_congr_left
          intro k hk
          cases r.rhs.kinds[k]? <;> simp
      _ = _ := congrArg (fun z => S.arity r.left + S.arity r.right + z) he
  rw [hh, cell_port_count]
  omega

/-- **Well-formedness makes the finite matching cover exactly all ports.** -/
theorem matching_count {S : Signature} {r : Rule S} (h : r.WellFormed) :
    2 * r.rhs.links.length = S.arity r.left + S.arity r.right +
      auxSum r.rhs.kinds + r.rhs.kinds.length := by
  have h₁ := h.1.length_le_of_subset h.2.1
  have h₂ := (ports_nodup r).length_le_of_subset h.2.2
  rw [ends_length, ports_length] at h₁ h₂
  omega

/-- **The footprint can fall only by splitting the rule graph** [disp]. -/
theorem footprint_bound {S : Signature} {r : Rule S} (h : r.WellFormed) :
    -2 * ((components r : Int) - 1) ≤ deltaPhi r := by
  have hc := edges_add_components_ge_vertices r
  have hp := matching_count h
  unfold vertices at hc
  unfold deltaPhi kindPhi
  omega

/-- **A connected rule never lowers the footprint** [disp]. -/
theorem connected_nondecreasing {S : Signature} {r : Rule S}
    (h : r.WellFormed) (hc : Connected r) : 0 ≤ deltaPhi r := by
  have hb := footprint_bound h
  unfold Connected at hc
  rw [hc] at hb
  simpa using hb

/-- Exact signed changes for all six combinator rules. -/
theorem comb_deltaPhi : combTable.map deltaPhi = [-2, -2, 2, 2, -2, -2] := by decide

/-- All six rules satisfy the bound, including the zero-component empty RHS. -/
theorem comb_footprint_bounds : ∀ r ∈ combTable,
    -2 * ((components r : Int) - 1) ≤ deltaPhi r := by decide

/-- All rules attain the lower bound except the commutation square, whose
single graph cycle contributes a slack of two. "Meet the bound" here means
satisfy the inequality, not equality on every rule. -/
theorem comb_footprint_slack : combTable.map (fun r =>
    deltaPhi r + 2 * ((components r : Int) - 1)) = [0, 0, 0, 2, 0, 0] := by decide

end TreeCalculus.Ix.Rev
