/-
# Representation correctness of the concrete input conversion

`r15HeapEncode_correct` derives validity, canonicality, extensional expansion,
preservation of older roots and a constructor-node allocation bound for the
actual `r15HeapEncode` algorithm. It assumes only the corresponding initial
store invariants, discharged for the empty initial store by
`r15HeapEncode_empty`. No refinement or resource bound is a result-record field.

Not proved here. This is the input/representation part of evaluator refinement.
It does not yet prove the general `EvalMS` simulation or the total concrete
polynomial, and does not bound temporary storage for raw-tree conversion.
-/
import TreeCalculus.ReflHeap15Output

namespace TreeCalculus
namespace Tree

/-- Specification-level interpretation of every complete memo key and result.
Invalid rows cause failure; they are never filtered out. The evaluator does
not execute this expansion when looking up a key. -/
def r15HeapMemoExpand (H : r15HeapStore) : r15HeapMemo → Option Memo
  | [] => some []
  | (k, r) :: M => do
      let f ← r15HeapExpand H k.functionRoot
      let x ← r15HeapExpand H k.argumentRoot
      let v ← r15HeapExpand H r
      let rest ← r15HeapMemoExpand H M
      return (f, x, v) :: rest

theorem r15HeapMemoExpand_invalid_control :
    r15HeapMemoExpand [.leaf] [(⟨0, 1⟩, 0)] = none := by decide

def r15HeapExtends (H K : r15HeapStore) : Prop :=
  H.length ≤ K.length ∧
    ∀ a, a < H.length → r15HeapExpand K a = r15HeapExpand H a

theorem r15HeapExtends_trans {H K L : r15HeapStore}
    (h : r15HeapExtends H K) (k : r15HeapExtends K L) : r15HeapExtends H L := by
  refine ⟨Nat.le_trans h.1 k.1, ?_⟩
  intro a ha
  exact (k.2 a (Nat.lt_of_lt_of_le ha h.1)).trans (h.2 a ha)

theorem r15HeapInternM_exists (S : r15HeapMachine) (c : r15HeapCell)
    (hc : r15HeapCell_valid S.store.length c = true) :
    ∃ a S', r15HeapInternM c S = some (a, S') := by
  obtain ⟨q, hq⟩ := r15HeapIntern_exists S.store c hc
  simp only [r15HeapInternM, hq]
  exact ⟨_, _, rfl⟩

theorem r15HeapInternM_correct {S S' : r15HeapMachine} {c : r15HeapCell} {a : Nat}
    (hH : r15HeapOK S.store) (hcan : r15HeapCanonical S.store)
    (h : r15HeapInternM c S = some (a, S')) :
    r15HeapOK S'.store ∧ r15HeapCanonical S'.store ∧
    r15HeapExpand S'.store a = r15HeapCell_value (r15HeapExpand S.store) c ∧
    r15HeapExtends S.store S'.store ∧ S'.store.length ≤ S.store.length + 1 := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    obtain ⟨hold, hvalue, hlen, halloc⟩ := r15HeapIntern_expansion hH hq
    refine ⟨(r15HeapIntern_OK hH hq).1, r15HeapIntern_canonical hH hcan hq,
      hvalue, ⟨?_, hold⟩, ?_⟩
    · change S.store.length ≤ q.store.length
      omega
    · change q.store.length ≤ S.store.length + 1
      omega

/-- Every encoded input has a canonical rooted graph; equal-looking input
subtrees are interned by an actual scan, not assigned a canonical address by
an oracle or assumed equality invariant. -/
theorem r15HeapEncode_correct (t : Tree) (S : r15HeapMachine)
    (hH : r15HeapOK S.store) (hcan : r15HeapCanonical S.store) :
    ∃ a S', r15HeapEncode t S = some (a, S') ∧
      r15HeapOK S'.store ∧ r15HeapCanonical S'.store ∧
      r15HeapExpand S'.store a = some t ∧ r15HeapExtends S.store S'.store ∧
      S'.store.length ≤ S.store.length + t.size := by
  induction t generalizing S with
  | leaf =>
    obtain ⟨a, S', h⟩ := r15HeapInternM_exists S .leaf rfl
    obtain ⟨hOK, hC, hv, hext, hlen⟩ := r15HeapInternM_correct hH hcan h
    exact ⟨a, S', h, hOK, hC, hv, hext, hlen⟩
  | stem t ih =>
    obtain ⟨a, S1, h1, hOK1, hC1, hv1, hext1, hlen1⟩ := ih S hH hcan
    have ha := r15HeapExpand_address hv1
    obtain ⟨r, S2, h2⟩ := r15HeapInternM_exists S1 (.stem a)
      (by simpa [r15HeapCell_valid] using ha)
    obtain ⟨hOK2, hC2, hv2, hext2, hlen2⟩ := r15HeapInternM_correct hOK1 hC1 h2
    refine ⟨r, S2, ?_, hOK2, hC2, ?_, r15HeapExtends_trans hext1 hext2, ?_⟩
    · change (r15HeapEncode t S).bind
        (fun q => r15HeapInternM (.stem q.1) q.2) = some (r, S2)
      rw [h1]
      exact h2
    · simpa [r15HeapCell_value, hv1] using hv2
    · simp only [Tree.size]; omega
  | fork t u iht ihu =>
    obtain ⟨a, S1, h1, hOK1, hC1, hv1, hext1, hlen1⟩ := iht S hH hcan
    obtain ⟨b, S2, h2, hOK2, hC2, hv2, hext2, hlen2⟩ := ihu S1 hOK1 hC1
    have ha := r15HeapExpand_address hv1
    have hb := r15HeapExpand_address hv2
    have hv1' : r15HeapExpand S2.store a = some t := (hext2.2 a ha).trans hv1
    obtain ⟨r, S3, h3⟩ := r15HeapInternM_exists S2 (.fork a b)
      (by simp [r15HeapCell_valid, Nat.lt_of_lt_of_le ha hext2.1, hb])
    obtain ⟨hOK3, hC3, hv3, hext3, hlen3⟩ := r15HeapInternM_correct hOK2 hC2 h3
    refine ⟨r, S3, ?_, hOK3, hC3, ?_,
      r15HeapExtends_trans (r15HeapExtends_trans hext1 hext2) hext3, ?_⟩
    · change (r15HeapEncode t S).bind (fun q =>
        (r15HeapEncode u q.2).bind (fun v =>
          r15HeapInternM (.fork q.1 v.1) v.2)) = some (r, S3)
      rw [h1]
      change (r15HeapEncode u S1).bind
        (fun v => r15HeapInternM (.fork a v.1) v.2) = some (r, S3)
      rw [h2]
      exact h3
    · simpa [r15HeapCell_value, hv1', hv2] using hv3
    · simp only [Tree.size]; omega

theorem r15HeapEncode_empty (t : Tree) :
    ∃ a S, r15HeapEncode t {} = some (a, S) ∧
      r15HeapOK S.store ∧ r15HeapCanonical S.store ∧
      r15HeapExpand S.store a = some t ∧ S.store.length ≤ t.size := by
  obtain ⟨a, S, h, hOK, hcan, hv, _, hlen⟩ :=
    r15HeapEncode_correct t {} trivial r15Heap_empty_canonical
  exact ⟨a, S, h, hOK, hcan, hv, by simpa using hlen⟩

/-- Address keys implement exactly the full extensional function/argument
keys once the allocator's canonical-store theorem applies. Neither the safe
root nor its environment is projected away. -/
theorem r15HeapKey_extensional_iff {H : r15HeapStore} (hH : r15HeapCanonical H)
    {k l : r15HeapKey} {f g x y : Tree}
    (hf : r15HeapExpand H k.functionRoot = some f)
    (hg : r15HeapExpand H l.functionRoot = some g)
    (hx : r15HeapExpand H k.argumentRoot = some x)
    (hy : r15HeapExpand H l.argumentRoot = some y) :
    k = l ↔ f = g ∧ x = y := by
  constructor
  · intro h
    subst l
    exact ⟨Option.some.inj (hf.symm.trans hg), Option.some.inj (hx.symm.trans hy)⟩
  · rintro ⟨rfl, rfl⟩
    have hfun := hH k.functionRoot l.functionRoot f hf hg
    have harg := hH k.argumentRoot l.argumentRoot x hx hy
    cases k
    cases l
    simp_all

/-- An actual `EvalMS` run records uncharged leaf/stem misses as well as
charged fork misses. Its table still grows by at most three times the charged
dispatch count plus one. Thus a dispatch bound alone must be multiplied by
the cost of nontrivial rows, but need not hide arbitrarily many free inserts. -/
theorem r15HeapEvalMS_memo_growth {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat}
    (h : EvalMS p M a b r n M') : M'.length ≤ M.length + 3 * n + 1 := by
  induction h with
  | lit | hit _ _ => omega
  | leaf _ | stem _ | k _ | tleaf _ => simp only [List.length_cons]; omega
  | sk _ _ ih | tstem _ _ ih => simp only [List.length_cons]; omega
  | s _ _ _ _ _ ih1 ih2 ih3 => simp only [List.length_cons]; omega
  | tfork _ _ _ ih1 ih2 => simp only [List.length_cons]; omega

end Tree
end TreeCalculus
