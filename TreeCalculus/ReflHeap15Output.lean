/-
# An explicit graph-output wire format

The alphabet has five symbols. Unary addresses and constructor tags are
serialized together with the complete allocated constructor store and the
delivered root. `r15HeapGraph_length_bound` bounds this actual encoding for
any well-formed store; it does not use expanded output size. Memo rows are
retained machine storage, not part of the delivered value.

Not proved here. A decoder round trip, minimal reachable-graph extraction,
expanded-tree serialization, and the final compiled-program heap separation
are not established. The resource unit is one alphabet symbol, not one byte.
The charged output routine is a specified list-machine model, not a bound on
the execution time of Lean's own implementation of lists.
-/
import TreeCalculus.ReflHeap15Eval

namespace TreeCalculus
namespace Tree

inductive r15HeapWire where
  | leafTag | stemTag | forkTag | one | zero
  deriving DecidableEq, Repr

def r15HeapWireNat (a : Nat) : List r15HeapWire :=
  List.replicate a .one ++ [.zero]

def r15HeapWireCell : r15HeapCell → List r15HeapWire
  | .leaf => [.leafTag]
  | .stem a => .stemTag :: r15HeapWireNat a
  | .fork a b => .forkTag :: (r15HeapWireNat a ++ r15HeapWireNat b)

def r15HeapStore_words : r15HeapStore → Nat
  | [] => 0
  | c :: H => r15HeapCell_words c + r15HeapStore_words H

def r15HeapWireStore : r15HeapStore → List r15HeapWire
  | [] => []
  | c :: H => r15HeapWireCell c ++ r15HeapWireStore H

/-- Cells are serialized newest first; the header supplies the total count,
so their stable allocation addresses are recoverable from their positions. -/
def r15HeapWireGraph (H : r15HeapStore) (a : r15HeapAddr) : List r15HeapWire :=
  r15HeapWireNat H.length ++ r15HeapWireNat a ++ r15HeapWireStore H

theorem r15HeapWireNat_length (a : Nat) : (r15HeapWireNat a).length = a + 1 := by
  simp [r15HeapWireNat]

theorem r15HeapWireCell_length (c : r15HeapCell) :
    (r15HeapWireCell c).length = r15HeapCell_words c := by
  cases c <;> simp [r15HeapWireCell, r15HeapWireNat_length, r15HeapCell_words] <;> omega

theorem r15HeapWireStore_length (H : r15HeapStore) :
    (r15HeapWireStore H).length = r15HeapStore_words H := by
  induction H with
  | nil => rfl
  | cons c H ih =>
    simp only [r15HeapWireStore, List.length_append, r15HeapWireCell_length,
      ih, r15HeapStore_words]

theorem r15HeapWireGraph_length (H : r15HeapStore) (a : r15HeapAddr) :
    (r15HeapWireGraph H a).length = H.length + a + 2 + r15HeapStore_words H := by
  simp only [r15HeapWireGraph, List.length_append, r15HeapWireNat_length,
    r15HeapWireStore_length]
  omega

theorem r15HeapStore_words_bound (H : r15HeapStore) (hH : r15HeapOK H) :
    r15HeapStore_words H ≤ H.length * (2 * H.length + 3) := by
  induction H with
  | nil => simp [r15HeapStore_words]
  | cons c H ih =>
    obtain ⟨hH, hc⟩ := hH
    have hw := r15HeapCell_words_bound hc
    have hi := ih hH
    simp only [r15HeapStore_words, List.length_cons, Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul] at hi ⊢
    omega

theorem r15HeapGraph_length_bound (H : r15HeapStore) (hH : r15HeapOK H)
    (a : r15HeapAddr) (ha : a < H.length) :
    (r15HeapWireGraph H a).length ≤ 5 * (H.length + 1) ^ 2 := by
  rw [r15HeapWireGraph_length]
  have ha' : a ≤ H.length := Nat.le_of_lt ha
  have hprod : H.length * (2 * H.length) = 2 * (H.length * H.length) :=
    Nat.mul_left_comm H.length 2 H.length
  have hw : r15HeapStore_words H ≤ 2 * (H.length * H.length) + 3 * H.length := by
    have hw0 := r15HeapStore_words_bound H hH
    simpa only [Nat.mul_add, hprod, Nat.mul_comm H.length 3] using hw0
  calc
    H.length + a + 2 + r15HeapStore_words H ≤
        H.length + H.length + 2 + (2 * (H.length * H.length) + 3 * H.length) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left ha' H.length) 2) hw
    _ ≤ 5 * (H.length + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.add_mul,
        Nat.mul_add, Nat.one_mul]
      omega

/-- Writing a graph is a paid phase. The previous heap and memo remain live
while the output buffer is produced. Temporary list/encoder workspace is
separate from the retained output. -/
def r15HeapDeliverGraphM (a : r15HeapAddr) : r15HeapM (List r15HeapWire) := fun S =>
  if a < S.store.length then
    let out := r15HeapWireGraph S.store a
    some (out, r15HeapCharge S
      { steps := (out.length + 1) ^ 2 + S.store.length + a + 1,
        allocated := out.length, retained := out.length,
        workspace := 2 * out.length + S.store.length + a + 2 })
  else none

/-- Expanded size is a separate specification. No polynomial bound on it is
inferred from the graph encoding bound. -/
def r15HeapExpandedOutputSize (H : r15HeapStore) (a : r15HeapAddr) : Option Nat :=
  (r15HeapExpand H a).map Tree.size

theorem r15Heap_graph_expanded_control :
    r15HeapExpandedOutputSize [.fork 1 1, .fork 0 0, .leaf] 2 = some 7 ∧
    (r15HeapWireGraph [.fork 1 1, .fork 0 0, .leaf] 2).length = 16 := by decide

end Tree
end TreeCalculus
