/-
# Raw specification-success refinement for the paid wire reader

Successful old raw parsing determines the input wire exactly. This inverse
is proved from the real recursive parser equations, then composed with the
independent elementary reader roundtrip. No parser result or cost field is
assumed as machine adequacy. The all-raw termination/resource theorem is in
ParseTotal; complete None/failure equivalence remains a separate obligation.

Not proved here: external byte/token layout construction, raw evaluator
failure classification or host runtime.
-/
import TreeCalculus.ReflHeapPushParseTotal

namespace TreeCalculus
namespace Tree

private theorem rhpRead_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

theorem rhpReadWireNat_inverse {xs tail : List r15HeapWire} {n : Nat}
    (h : r15HeapReadWireNat xs = some (n, tail)) : xs = r15HeapWireNat n ++ tail := by
  induction xs generalizing n tail with
  | nil => cases h
  | cons x xs ih =>
    cases x with
    | leafTag => cases h
    | stemTag => cases h
    | forkTag => cases h
    | zero => cases h; rfl
    | one =>
      cases hn : r15HeapReadWireNat xs with
      | none => rw [r15HeapReadWireNat, hn] at h; cases h
      | some q =>
        obtain ⟨m, rest⟩ := q
        rw [r15HeapReadWireNat, hn] at h
        cases h
        rw [ih hn]
        rfl

theorem rhpReadWireCell_inverse {xs tail : List r15HeapWire} {c : r15HeapCell}
    (h : r15HeapReadWireCell xs = some (c, tail)) : xs = r15HeapWireCell c ++ tail := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    cases x with
    | one => cases h
    | zero => cases h
    | leafTag => cases h; rfl
    | stemTag =>
      cases hn : r15HeapReadWireNat xs with
      | none => rw [r15HeapReadWireCell, hn] at h; cases h
      | some q =>
        obtain ⟨a, rest⟩ := q
        rw [r15HeapReadWireCell, hn] at h
        cases h
        rw [rhpReadWireNat_inverse hn]
        rfl
    | forkTag =>
      cases hA : r15HeapReadWireNat xs with
      | none => rw [r15HeapReadWireCell, hA] at h; cases h
      | some qA =>
        obtain ⟨a, rest⟩ := qA
        cases hB : r15HeapReadWireNat rest with
        | none => simp only [r15HeapReadWireCell, hA, hB, rhpRead_bind] at h; cases h
        | some qB =>
          obtain ⟨b, final⟩ := qB
          simp only [r15HeapReadWireCell, hA, hB, rhpRead_bind] at h
          cases h
          rw [rhpReadWireNat_inverse hA, rhpReadWireNat_inverse hB]
          simp only [r15HeapWireCell, List.cons_append, List.append_assoc]

theorem rhpReadWireStore_inverse (n : Nat) {xs tail : List r15HeapWire} {H : r15HeapStore}
    (h : r15HeapReadWireStore n xs = some (H, tail)) :
    H.length = n ∧ xs = r15HeapWireStore H ++ tail := by
  induction n generalizing xs H tail with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases hc : r15HeapReadWireCell xs with
    | none => rw [r15HeapReadWireStore, hc] at h; cases h
    | some qC =>
      obtain ⟨c, rest⟩ := qC
      cases hs : r15HeapReadWireStore n rest with
      | none => simp only [r15HeapReadWireStore, hc, hs, rhpRead_bind] at h; cases h
      | some qH =>
        obtain ⟨K, final⟩ := qH
        simp only [r15HeapReadWireStore, hc, hs, rhpRead_bind] at h
        cases h
        obtain ⟨hlen, hrest⟩ := ih hs
        refine ⟨by simp only [List.length_cons, hlen], ?_⟩
        rw [rhpReadWireCell_inverse hc, hrest]
        simp only [r15HeapWireStore, List.append_assoc]

theorem rhpReadWireGraph_inverse {xs : List r15HeapWire} {H : r15HeapStore} {a : Nat}
    (h : r15HeapReadWireGraph xs = some (H, a)) : xs = r15HeapWireGraph H a := by
  cases hN : r15HeapReadWireNat xs with
  | none => rw [r15HeapReadWireGraph, hN] at h; cases h
  | some qN =>
    obtain ⟨n, rest⟩ := qN
    cases hA : r15HeapReadWireNat rest with
    | none => simp only [r15HeapReadWireGraph, hN, hA, rhpRead_bind] at h; cases h
    | some qA =>
      obtain ⟨root, cells⟩ := qA
      cases hH : r15HeapReadWireStore n cells with
      | none => simp only [r15HeapReadWireGraph, hN, hA, hH, rhpRead_bind] at h; cases h
      | some qH =>
        obtain ⟨K, final⟩ := qH
        cases final with
        | cons x tail => simp only [r15HeapReadWireGraph, hN, hA, hH, rhpRead_bind] at h; cases h
        | nil =>
          simp only [r15HeapReadWireGraph, hN, hA, hH, rhpRead_bind] at h
          cases h
          obtain ⟨hlen, hcells⟩ := rhpReadWireStore_inverse n hH
          rw [rhpReadWireNat_inverse hN, rhpReadWireNat_inverse hA, hcells]
          simp only [r15HeapWireGraph, hlen, List.append_nil, List.append_assoc]

/-- The specification accepts exactly the canonical serialization for
this store and root. No reachability or graph-validity test is implicit. -/
theorem rhpReadWireGraph_iff (xs : List r15HeapWire) (H : r15HeapStore) (a : Nat) :
    r15HeapReadWireGraph xs = some (H, a) ↔ xs = r15HeapWireGraph H a :=
  ⟨rhpReadWireGraph_inverse, fun h => h.symm ▸ r15HeapWireGraph_roundtrip H a⟩

/-- Every ACTUAL successful specification parse is realized by the elementary
reader, with exact raw-store/address representation and a linear bound. -/
theorem rhpParse_spec_success {xs : List r15HeapWire} {H : r15HeapStore} {a : Nat}
    (h : r15HeapReadWireGraph xs = some (H, a)) :
    rhpParseRuns (.start xs) (.done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a))
      (rhpParseBudget xs) := by
  have he := rhpReadWireGraph_inverse h
  simpa only [he] using rhpParse_graph_runs H a

end Tree
end TreeCalculus
