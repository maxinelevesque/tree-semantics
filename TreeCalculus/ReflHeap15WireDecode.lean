/-
# A parser and exact value interpretation for the delivered whole-store wire

The parser reconstructs allocation order, every cell and the designated root;
it neither deduplicates nor silently removes unreachable cells. Roundtrip is
unconditional on raw stores. Value interpretation uses the original expansion.

Not proved here: a charged parser/emitter implementation or physical delivery
adequacy. The numerical separation imported below has that explicit boundary.
-/
import TreeCalculus.ReflHeap15Bounded

namespace TreeCalculus
namespace Tree

def r15HeapReadWireNat : List r15HeapWire → Option (Nat × List r15HeapWire)
  | [] => none
  | .one :: xs => do
      let (n, rest) ← r15HeapReadWireNat xs
      return (n + 1, rest)
  | .zero :: xs => some (0, xs)
  | _ => none

theorem r15HeapReadWireNat_append (n : Nat) (tail : List r15HeapWire) :
    r15HeapReadWireNat (r15HeapWireNat n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (r15HeapReadWireNat (r15HeapWireNat n ++ tail)).bind
      (fun q => some (q.1 + 1, q.2)) = some (n + 1, tail)
    rw [ih]
    rfl

def r15HeapReadWireCell : List r15HeapWire → Option (r15HeapCell × List r15HeapWire)
  | .leafTag :: xs => some (.leaf, xs)
  | .stemTag :: xs => do
      let (a, rest) ← r15HeapReadWireNat xs
      return (.stem a, rest)
  | .forkTag :: xs => do
      let (a, rest) ← r15HeapReadWireNat xs
      let (b, tail) ← r15HeapReadWireNat rest
      return (.fork a b, tail)
  | _ => none

theorem r15HeapReadWireCell_append (c : r15HeapCell) (tail : List r15HeapWire) :
    r15HeapReadWireCell (r15HeapWireCell c ++ tail) = some (c, tail) := by
  cases c with
  | leaf => rfl
  | stem a =>
    change (r15HeapReadWireNat (r15HeapWireNat a ++ tail)).bind
      (fun q => some (r15HeapCell.stem q.1, q.2)) = some (r15HeapCell.stem a, tail)
    rw [r15HeapReadWireNat_append]
    rfl
  | fork a b =>
    simp only [r15HeapWireCell, List.cons_append, List.append_assoc, r15HeapReadWireCell]
    rw [r15HeapReadWireNat_append]
    change (r15HeapReadWireNat (r15HeapWireNat b ++ tail)).bind
      (fun q => some (r15HeapCell.fork a q.1, q.2)) = some (r15HeapCell.fork a b, tail)
    rw [r15HeapReadWireNat_append]
    rfl

def r15HeapReadWireStore : Nat → List r15HeapWire → Option (r15HeapStore × List r15HeapWire)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (c, rest) ← r15HeapReadWireCell xs
      let (H, tail) ← r15HeapReadWireStore n rest
      return (c :: H, tail)

theorem r15HeapReadWireStore_append (H : r15HeapStore) (tail : List r15HeapWire) :
    r15HeapReadWireStore H.length (r15HeapWireStore H ++ tail) = some (H, tail) := by
  induction H with
  | nil => rfl
  | cons c H ih =>
    simp only [List.length_cons, r15HeapWireStore, List.append_assoc, r15HeapReadWireStore]
    rw [r15HeapReadWireCell_append]
    change (r15HeapReadWireStore H.length (r15HeapWireStore H ++ tail)).bind
      (fun q => some (c :: q.1, q.2)) = some (c :: H, tail)
    rw [ih]
    rfl

def r15HeapReadWireGraph (xs : List r15HeapWire) : Option (r15HeapStore × Nat) := do
  let (n, rest) ← r15HeapReadWireNat xs
  let (a, rest) ← r15HeapReadWireNat rest
  let (H, tail) ← r15HeapReadWireStore n rest
  match tail with
  | [] => return (H, a)
  | _ => none

theorem r15HeapWireGraph_roundtrip (H : r15HeapStore) (a : Nat) :
    r15HeapReadWireGraph (r15HeapWireGraph H a) = some (H, a) := by
  simp only [r15HeapWireGraph, List.append_assoc, r15HeapReadWireGraph]
  rw [r15HeapReadWireNat_append]
  change (r15HeapReadWireNat (r15HeapWireNat a ++ r15HeapWireStore H)).bind
    (fun q => (r15HeapReadWireStore H.length q.2).bind (fun w =>
      match w.2 with
      | [] => some (w.1, q.1)
      | _ => none)) = some (H, a)
  rw [r15HeapReadWireNat_append]
  have hs := r15HeapReadWireStore_append H []
  simp only [List.append_nil] at hs
  change (r15HeapReadWireStore H.length (r15HeapWireStore H)).bind (fun w =>
    match w.2 with
    | [] => some (w.1, a)
    | _ => none) = some (H, a)
  rw [hs]
  rfl

/-- Specification-level value interpretation. Expanding this value can be
exponential; it is not a stage of the polynomial graph-delivery pipeline. -/
def r15HeapWireValue (xs : List r15HeapWire) : Option Tree := do
  let (H, a) ← r15HeapReadWireGraph xs
  r15HeapExpand H a

theorem r15HeapWireValue_roundtrip (H : r15HeapStore) (a : Nat) :
    r15HeapWireValue (r15HeapWireGraph H a) = r15HeapExpand H a := by
  unfold r15HeapWireValue
  rw [r15HeapWireGraph_roundtrip]
  rfl

theorem r15HeapDelivered_value {T : r15HeapMachine} {a : Nat} {v : Tree}
    {out : List r15HeapWire} (hwire : out = r15HeapWireGraph T.store a)
    (hv : r15HeapExpand T.store a = some v) : r15HeapWireValue out = some v := by
  rw [hwire, r15HeapWireValue_roundtrip, hv]

/-- The actual paid same-code pipeline delivers a compact parseable graph of
the intended value. Reader execution and expanded writing are not charged by
this corollary. Numerical work/peak bounds remain on the identical pipeline
in `r15HeapFixed_numerical_separation`, not on a substituted output routine. -/
theorem r15HeapFixed_wire_readback (j : Nat) (s : Tree) :
    ∃ r out T,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      r15HeapReadWireGraph out = some (T.store, r) ∧
      r15HeapWireValue out = some (rps14Doubled s (j + 1)) ∧
      out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 := by
  obtain ⟨n, r, out, T, N, hp, he, hm, hv, hn, hc, hq, hl, hw, hg,
    ht, hord, hsize⟩ := r15HeapFixed_polynomial_graph j s
  refine ⟨r, out, T, hp, ?_, r15HeapDelivered_value hw hv, hg⟩
  rw [hw, r15HeapWireGraph_roundtrip]

end Tree
end TreeCalculus
