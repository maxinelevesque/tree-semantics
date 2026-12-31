/-
# Full-key memo interpretation and store-extension transport

The decoder preserves every row, including duplicates, and rejects invalid
references. Canonicality is used only where extensional equality must imply
address equality. Memo correctness, rather than a uniqueness field in a heap
record, makes all duplicate results agree. These lemmas connect the actual
linear address-key lookup with `Memo.Has` and `Miss` in `Optimal`.

Not proved here. General evaluator refinement and complete concrete time/peak
bounds remain separate obligations; downstream drafts await validation.
-/
import TreeCalculus.ReflHeap15Correct

namespace TreeCalculus
namespace Tree

theorem r15HeapExtends_refl (H : r15HeapStore) : r15HeapExtends H H :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem r15HeapExtends_value {H K : r15HeapStore} (h : r15HeapExtends H K)
    {a : Nat} {t : Tree} (ha : r15HeapExpand H a = some t) :
    r15HeapExpand K a = some t :=
  (h.2 a (r15HeapExpand_address ha)).trans ha

theorem r15HeapMemoExpand_cons {H : r15HeapStore} {k : r15HeapKey} {r : Nat}
    {A : r15HeapMemo} {M : Memo} :
    r15HeapMemoExpand H ((k, r) :: A) = some M ↔
      ∃ f x v N, r15HeapExpand H k.functionRoot = some f ∧
        r15HeapExpand H k.argumentRoot = some x ∧
        r15HeapExpand H r = some v ∧ r15HeapMemoExpand H A = some N ∧
        M = (f, x, v) :: N := by
  change
    ((r15HeapExpand H k.functionRoot).bind fun f =>
      (r15HeapExpand H k.argumentRoot).bind fun x =>
        (r15HeapExpand H r).bind fun v =>
          (r15HeapMemoExpand H A).bind fun N =>
            some ((f, x, v) :: N)) = some M ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨f, hf, x, hx, v, hv, N, hN, h⟩
    exact ⟨f, x, v, N, hf, hx, hv, hN, h.symm⟩
  · rintro ⟨f, x, v, N, hf, hx, hv, hN, rfl⟩
    exact ⟨f, hf, x, hx, v, hv, N, hN, rfl⟩

theorem r15HeapMemoExpand_length {H : r15HeapStore} {A : r15HeapMemo} {M : Memo}
    (h : r15HeapMemoExpand H A = some M) : A.length = M.length := by
  induction A generalizing M with
  | nil =>
    have e : M = [] := by simpa [r15HeapMemoExpand] using h.symm
    subst M
    rfl
  | cons e A ih =>
    obtain ⟨k, r⟩ := e
    obtain ⟨f, x, v, N, _, _, _, hN, rfl⟩ := r15HeapMemoExpand_cons.1 h
    simp only [List.length_cons, ih hN]

theorem r15HeapMemoExpand_extend {H K : r15HeapStore} (he : r15HeapExtends H K)
    {A : r15HeapMemo} {M : Memo} (h : r15HeapMemoExpand H A = some M) :
    r15HeapMemoExpand K A = some M := by
  induction A generalizing M with
  | nil => simpa only [r15HeapMemoExpand] using h
  | cons e A ih =>
    obtain ⟨k, r⟩ := e
    obtain ⟨f, x, v, N, hf, hx, hv, hN, rfl⟩ := r15HeapMemoExpand_cons.1 h
    exact r15HeapMemoExpand_cons.2
      ⟨f, x, v, N, r15HeapExtends_value he hf, r15HeapExtends_value he hx,
        r15HeapExtends_value he hv, ih hN, rfl⟩

theorem r15HeapMemoExpand_bound {H : r15HeapStore} {A : r15HeapMemo} {M : Memo}
    (h : r15HeapMemoExpand H A = some M) : r15HeapMemoBound H.length A := by
  induction A generalizing M with
  | nil => intro e he; cases he
  | cons e A ih =>
    obtain ⟨k, r⟩ := e
    obtain ⟨f, x, v, N, hf, hx, hv, hN, _⟩ := r15HeapMemoExpand_cons.1 h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨r15HeapExpand_address hf, r15HeapExpand_address hx, r15HeapExpand_address hv⟩
    · exact ih hN e he

/-- Exact row correspondence, retaining order/multiplicity at the decoder
level while exposing membership in either representation. -/
theorem r15HeapMemoExpand_member {H : r15HeapStore} {A : r15HeapMemo} {M : Memo}
    (h : r15HeapMemoExpand H A = some M) (f x v : Tree) :
    (f, x, v) ∈ M ↔ ∃ k r, (k, r) ∈ A ∧
      r15HeapExpand H k.functionRoot = some f ∧
      r15HeapExpand H k.argumentRoot = some x ∧ r15HeapExpand H r = some v := by
  induction A generalizing M with
  | nil =>
    have e : M = [] := by simpa [r15HeapMemoExpand] using h.symm
    subst M
    simp
  | cons e A ih =>
    obtain ⟨k, r⟩ := e
    obtain ⟨g, y, w, N, hg, hy, hw, hN, rfl⟩ := r15HeapMemoExpand_cons.1 h
    constructor
    · intro hm
      rcases List.mem_cons.1 hm with hm | hm
      · have ef : f = g := congrArg Prod.fst hm
        have ex : x = y := congrArg (fun q : Tree × Tree × Tree => q.2.1) hm
        have ev : v = w := congrArg (fun q : Tree × Tree × Tree => q.2.2) hm
        subst g; subst y; subst w
        exact ⟨k, r, List.mem_cons_self, hg, hy, hw⟩
      · obtain ⟨j, s, hj, hf, hx, hv⟩ := (ih hN).1 hm
        exact ⟨j, s, List.mem_cons_of_mem _ hj, hf, hx, hv⟩
    · rintro ⟨j, s, hj, hf, hx, hv⟩
      rcases List.mem_cons.1 hj with hj | hj
      · have ej : j = k := congrArg Prod.fst hj
        have es : s = r := congrArg Prod.snd hj
        subst j; subst s
        have ef := Option.some.inj (hf.symm.trans hg)
        have ex := Option.some.inj (hx.symm.trans hy)
        have ev := Option.some.inj (hv.symm.trans hw)
        subst g; subst y; subst w
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((ih hN).2 ⟨j, s, hj, hf, hx, hv⟩)

theorem r15HeapMemoRead_none_iff (A : r15HeapMemo) (k : r15HeapKey) :
    (r15HeapMemoRead A k).1 = none ↔ ∀ r, (k, r) ∉ A := by
  constructor
  · exact r15HeapMemoRead_miss
  · intro hn
    cases h : (r15HeapMemoRead A k).1 with
    | none => rfl
    | some r => exact (hn r (r15HeapMemoRead_sound h)).elim

theorem r15HeapMemoExpand_row {H : r15HeapStore} {A : r15HeapMemo} {M : Memo}
    (h : r15HeapMemoExpand H A = some M) {k : r15HeapKey} {r : Nat}
    (hr : (k, r) ∈ A) : ∃ f x v,
      r15HeapExpand H k.functionRoot = some f ∧
      r15HeapExpand H k.argumentRoot = some x ∧ r15HeapExpand H r = some v ∧
      (f, x, v) ∈ M := by
  induction A generalizing M with
  | nil => cases hr
  | cons e A ih =>
    obtain ⟨j, s⟩ := e
    obtain ⟨g, y, w, N, hg, hy, hw, hN, rfl⟩ := r15HeapMemoExpand_cons.1 h
    rcases List.mem_cons.1 hr with hr | hr
    · have ek : k = j := congrArg Prod.fst hr
      have er : r = s := congrArg Prod.snd hr
      subst j; subst s
      exact ⟨g, y, w, hg, hy, hw, List.mem_cons_self⟩
    · obtain ⟨f, x, v, hf, hx, hv, hm⟩ := ih hN hr
      exact ⟨f, x, v, hf, hx, hv, List.mem_cons_of_mem _ hm⟩

theorem r15HeapMemo_rows_functional {H : r15HeapStore} (hcan : r15HeapCanonical H)
    {A : r15HeapMemo} {M : Memo} (h : r15HeapMemoExpand H A = some M) (hM : MemoOK M)
    {k : r15HeapKey} {r s : Nat} (hr : (k, r) ∈ A) (hs : (k, s) ∈ A) : r = s := by
  obtain ⟨f, x, v, hf, hx, hv, hm⟩ := r15HeapMemoExpand_row h hr
  obtain ⟨g, y, w, hg, hy, hw, hn⟩ := r15HeapMemoExpand_row h hs
  have ef := Option.some.inj (hf.symm.trans hg)
  have ex := Option.some.inj (hx.symm.trans hy)
  subst g; subst y
  have ev : v = w := hM.det hm hn
  subst w
  exact hcan r s v hv hw

theorem r15HeapMemoRead_eq_some_iff {H : r15HeapStore} (hcan : r15HeapCanonical H)
    {A : r15HeapMemo} {M : Memo} (h : r15HeapMemoExpand H A = some M) (hM : MemoOK M)
    (k : r15HeapKey) (r : Nat) :
    (r15HeapMemoRead A k).1 = some r ↔ (k, r) ∈ A := by
  constructor
  · exact r15HeapMemoRead_sound
  · intro hr
    cases he : (r15HeapMemoRead A k).1 with
    | none => exact (r15HeapMemoRead_miss he r hr).elim
    | some s =>
      have es := r15HeapMemo_rows_functional hcan h hM (r15HeapMemoRead_sound he) hr
      simpa only [es] using he

theorem r15HeapMemoRead_expanded_iff {H : r15HeapStore} (hcan : r15HeapCanonical H)
    {A : r15HeapMemo} {M : Memo} (h : r15HeapMemoExpand H A = some M) (hM : MemoOK M)
    {k : r15HeapKey} {f x v : Tree}
    (hf : r15HeapExpand H k.functionRoot = some f)
    (hx : r15HeapExpand H k.argumentRoot = some x) :
    (∃ r, (r15HeapMemoRead A k).1 = some r ∧ r15HeapExpand H r = some v) ↔
      (f, x, v) ∈ M := by
  constructor
  · rintro ⟨r, hr, hv⟩
    exact (r15HeapMemoExpand_member h f x v).2
      ⟨k, r, r15HeapMemoRead_sound hr, hf, hx, hv⟩
  · intro hm
    obtain ⟨j, r, hj, hg, hy, hv⟩ := (r15HeapMemoExpand_member h f x v).1 hm
    have ek : k = j := (r15HeapKey_extensional_iff hcan hf hg hx hy).2 ⟨rfl, rfl⟩
    subst j
    exact ⟨r, (r15HeapMemoRead_eq_some_iff hcan h hM k r).2 hj, hv⟩

theorem r15HeapMemoRead_miss_iff {H : r15HeapStore} (hcan : r15HeapCanonical H)
    {A : r15HeapMemo} {M : Memo} (h : r15HeapMemoExpand H A = some M)
    {k : r15HeapKey} {f x : Tree}
    (hf : r15HeapExpand H k.functionRoot = some f)
    (hx : r15HeapExpand H k.argumentRoot = some x) :
    (r15HeapMemoRead A k).1 = none ↔ Miss M.Has f x := by
  constructor
  · intro hn v hm
    obtain ⟨j, r, hj, hg, hy, _⟩ := (r15HeapMemoExpand_member h f x v).1 hm
    have ek : k = j := (r15HeapKey_extensional_iff hcan hf hg hx hy).2 ⟨rfl, rfl⟩
    subst j
    exact r15HeapMemoRead_miss hn r hj
  · intro hm
    apply (r15HeapMemoRead_none_iff A k).2
    intro r hr
    obtain ⟨g, y, v, hg, hy, hv, he⟩ := r15HeapMemoExpand_row h hr
    have ef := Option.some.inj (hf.symm.trans hg)
    have ex := Option.some.inj (hx.symm.trans hy)
    subst g; subst y
    exact hm v he

/-- The invariant describes actual storage and the decoded memo. It contains
no assumed evaluator simulation, running-time estimate or endpoint theorem. -/
def r15HeapModel (S : r15HeapMachine) (M : Memo) : Prop :=
  r15HeapOK S.store ∧ r15HeapCanonical S.store ∧
    r15HeapMemoExpand S.store S.memo = some M ∧ MemoOK M

theorem r15HeapModel_charge {S : r15HeapMachine} {M : Memo} (h : r15HeapModel S M)
    (e : r15HeapEvent) : r15HeapModel (r15HeapCharge S e) M := h

theorem r15HeapModel_empty : r15HeapModel {} [] :=
  ⟨trivial, r15Heap_empty_canonical, rfl, MemoOK.nil⟩

theorem r15HeapRead_cell {H : r15HeapStore} (hH : r15HeapOK H) {a : Nat} {t : Tree}
    (ha : r15HeapExpand H a = some t) :
    ∃ c, r15HeapLookup H a = some c ∧ r15HeapCell_value (r15HeapExpand H) c = some t := by
  obtain ⟨c, hc⟩ := r15HeapLookup_total H a (r15HeapExpand_address ha)
  exact ⟨c, hc, (r15HeapExpand_lookup hH hc).2.symm.trans ha⟩

theorem r15HeapRead_leaf_iff {H : r15HeapStore} (hH : r15HeapOK H) (a : Nat) :
    r15HeapLookup H a = some .leaf ↔ r15HeapExpand H a = some .leaf := by
  constructor
  · intro h
    exact (r15HeapExpand_lookup hH h).2
  · intro h
    obtain ⟨c, hc, hv⟩ := r15HeapRead_cell hH h
    have he := (r15HeapCell_value_leaf _ _).1 hv
    simpa only [he] using hc

theorem r15HeapRead_stem_iff {H : r15HeapStore} (hH : r15HeapOK H) (a : Nat) (t : Tree) :
    r15HeapExpand H a = some (.stem t) ↔
      ∃ u, r15HeapLookup H a = some (.stem u) ∧ r15HeapExpand H u = some t := by
  constructor
  · intro h
    obtain ⟨c, hc, hv⟩ := r15HeapRead_cell hH h
    obtain ⟨u, rfl, hu⟩ := (r15HeapCell_value_stem _ _ _).1 hv
    exact ⟨u, hc, hu⟩
  · rintro ⟨u, hu, ht⟩
    simpa [r15HeapCell_value, ht] using (r15HeapExpand_lookup hH hu).2

theorem r15HeapRead_fork_iff {H : r15HeapStore} (hH : r15HeapOK H) (a : Nat) (t s : Tree) :
    r15HeapExpand H a = some (.fork t s) ↔
      ∃ u v, r15HeapLookup H a = some (.fork u v) ∧
        r15HeapExpand H u = some t ∧ r15HeapExpand H v = some s := by
  constructor
  · intro h
    obtain ⟨c, hc, hv⟩ := r15HeapRead_cell hH h
    obtain ⟨u, v, rfl, hu, hv⟩ := (r15HeapCell_value_fork _ _ _ _).1 hv
    exact ⟨u, v, hc, hu, hv⟩
  · rintro ⟨u, v, hu, ht, hs⟩
    simpa [r15HeapCell_value, ht, hs] using (r15HeapExpand_lookup hH hu).2

end Tree
end TreeCalculus
