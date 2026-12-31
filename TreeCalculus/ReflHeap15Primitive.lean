/-
# Charged primitive operations and constructor inspection

Theorems here erase only ghost trace instrumentation. They retain the actual
store, complete memo and dispatch counter. K-literal inspection is related to
extensional expansion under proved store invariants; no canonical-address or
successful-evaluation premise is hidden in a result record.

Not proved here. Primitive correspondence alone is not evaluator refinement or
a total concrete resource theorem.
-/
import TreeCalculus.ReflHeap15Memo

namespace TreeCalculus
namespace Tree

theorem r15HeapBind_iff {α β : Type} (m : r15HeapM α) (f : α → r15HeapM β)
    (S T : r15HeapMachine) (y : β) :
    (m >>= f) S = some (y, T) ↔
      ∃ x U, m S = some (x, U) ∧ f x U = some (y, T) := by
  change (m S).bind (fun q => f q.1 q.2) = some (y, T) ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨x, U⟩, hx, hy⟩; exact ⟨x, U, hx, hy⟩
  · rintro ⟨x, U, hx, hy⟩; exact ⟨(x, U), hx, hy⟩

theorem r15HeapPure_iff {α : Type} (x y : α) (S T : r15HeapMachine) :
    (pure x : r15HeapM α) S = some (y, T) ↔ x = y ∧ S = T := by
  change (some (x, S) : Option (α × r15HeapMachine)) = some (y, T) ↔ _
  simp only [Option.some.injEq, Prod.mk.injEq]

def r15HeapStable (S T : r15HeapMachine) : Prop :=
  T.store = S.store ∧ T.memo = S.memo ∧ T.dispatches = S.dispatches

theorem r15HeapStable_refl (S : r15HeapMachine) : r15HeapStable S S := ⟨rfl, rfl, rfl⟩

theorem r15HeapStable_trans {S T U : r15HeapMachine} (h : r15HeapStable S T)
    (k : r15HeapStable T U) : r15HeapStable S U :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.trans h.2.2⟩

theorem r15HeapStable_charge (S : r15HeapMachine) (e : r15HeapEvent) :
    r15HeapStable S (r15HeapCharge S e) := ⟨rfl, rfl, rfl⟩

theorem r15HeapStable_model {S T : r15HeapMachine} (h : r15HeapStable S T)
    {M : Memo} (hM : r15HeapModel S M) : r15HeapModel T M := by
  rcases hM with ⟨hOK, hcan, hd, hm⟩
  exact ⟨by simpa only [h.1] using hOK, by simpa only [h.1] using hcan,
    by simpa only [h.1, h.2.1] using hd, hm⟩

theorem r15HeapStable_extends {S T : r15HeapMachine} (h : r15HeapStable S T) :
    r15HeapExtends S.store T.store := by
  rw [h.1]
  exact r15HeapExtends_refl _

theorem r15HeapReadM_spec {S T : r15HeapMachine} {a : Nat} {c : r15HeapCell}
    (h : r15HeapReadM a S = some (c, T)) :
    r15HeapLookup S.store a = some c ∧ r15HeapStable S T := by
  unfold r15HeapReadM at h
  dsimp only at h
  split at h
  · cases h
  · rename_i d hd
    cases h
    exact ⟨hd, r15HeapStable_charge _ _⟩

theorem r15HeapReadM_exists {S : r15HeapMachine} {a : Nat} {c : r15HeapCell}
    (h : r15HeapLookup S.store a = some c) :
    ∃ T, r15HeapReadM a S = some (c, T) := by
  unfold r15HeapLookup at h
  simp only [r15HeapReadM, h]
  exact ⟨_, rfl⟩

theorem r15HeapPay_spec {S T : r15HeapMachine} {e : r15HeapEvent} {u : Unit}
    (h : r15HeapPay e S = some (u, T)) : r15HeapStable S T := by
  cases h
  exact r15HeapStable_charge _ _

theorem r15HeapHold_spec {S T : r15HeapMachine} {a : Nat} {u : Unit}
    (h : r15HeapHoldM a S = some (u, T)) : r15HeapStable S T := r15HeapPay_spec h

theorem r15HeapDrop_spec {S T : r15HeapMachine} {a : Nat} {u : Unit}
    (h : r15HeapDropM a S = some (u, T)) : r15HeapStable S T := r15HeapPay_spec h

theorem r15HeapPush_spec {S T : r15HeapMachine} {a b : Nat} {u : Unit}
    (h : r15HeapPushM a b S = some (u, T)) : r15HeapStable S T := r15HeapPay_spec h

theorem r15HeapReturn_spec {S T : r15HeapMachine} {a b r v : Nat}
    (h : r15HeapReturnM a b r S = some (v, T)) : v = r ∧ r15HeapStable S T := by
  simp only [r15HeapReturnM, r15HeapBind_iff, r15HeapPure_iff] at h
  obtain ⟨u, U, hp, er, rfl⟩ := h
  exact ⟨er.symm, r15HeapPay_spec hp⟩

theorem r15HeapInternM_fields {S T : r15HeapMachine} {c : r15HeapCell} {a : Nat}
    (h : r15HeapInternM c S = some (a, T)) :
    T.memo = S.memo ∧ T.dispatches = S.dispatches := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem r15HeapInternM_model {S T : r15HeapMachine} {c : r15HeapCell} {a : Nat}
    {M : Memo} (hS : r15HeapModel S M) (h : r15HeapInternM c S = some (a, T)) :
    r15HeapModel T M ∧ r15HeapExtends S.store T.store ∧
    r15HeapExpand T.store a = r15HeapCell_value (r15HeapExpand S.store) c ∧
    T.dispatches = S.dispatches := by
  obtain ⟨ho, hc, hv, he, _⟩ := r15HeapInternM_correct hS.1 hS.2.1 h
  have hf := r15HeapInternM_fields h
  have hm : r15HeapMemoExpand T.store T.memo = some M := by
    rw [hf.1]
    exact r15HeapMemoExpand_extend he hS.2.2.1
  exact ⟨⟨ho, hc, hm, hS.2.2.2⟩, he, hv, hf.2⟩

theorem r15HeapMemoM_spec {S T : r15HeapMachine} {k : r15HeapKey} {q : Option Nat}
    (h : r15HeapMemoM k S = some (q, T)) :
    (r15HeapMemoRead S.memo k).1 = q ∧ r15HeapStable S T := by
  cases h
  exact ⟨rfl, r15HeapStable_charge _ _⟩

theorem r15HeapRecord_spec {S T : r15HeapMachine} {k : r15HeapKey} {r d : Nat}
    {u : Unit} {M : Memo} {f x v : Tree} (hS : r15HeapModel S M)
    (hf : r15HeapExpand S.store k.functionRoot = some f)
    (hx : r15HeapExpand S.store k.argumentRoot = some x)
    (hv : r15HeapExpand S.store r = some v) (hd : EvalD f x v)
    (h : r15HeapRecordM k r d S = some (u, T)) :
    r15HeapModel T ((f, x, v) :: M) ∧ T.store = S.store ∧
      T.dispatches = S.dispatches + d := by
  cases h
  refine ⟨⟨hS.1, hS.2.1, ?_, hS.2.2.2.cons hd⟩, rfl, rfl⟩
  exact r15HeapMemoExpand_cons.2 ⟨f, x, v, M, hf, hx, hv, hS.2.2.1, rfl⟩

theorem r15HeapKRoot_total {H : r15HeapStore} (hH : r15HeapOK H)
    {a : Nat} {t : Tree} (ha : r15HeapExpand H a = some t) :
    ∃ q, r15HeapKRoot H a = some q := by
  obtain ⟨c, hc, _⟩ := r15HeapRead_cell hH ha
  cases c with
  | leaf => exact ⟨none, by simp [r15HeapKRoot, hc]⟩
  | stem u => exact ⟨none, by simp [r15HeapKRoot, hc]⟩
  | fork u v =>
    have hv := (r15HeapExpand_lookup hH hc).1
    have huv : u < H.length ∧ v < H.length := by simpa [r15HeapCell_valid] using hv
    obtain ⟨d, hd⟩ := r15HeapLookup_total H u huv.1
    cases d with
    | leaf => exact ⟨some v, by simp [r15HeapKRoot, hc, hd]⟩
    | stem w => exact ⟨none, by simp [r15HeapKRoot, hc, hd]⟩
    | fork w z => exact ⟨none, by simp [r15HeapKRoot, hc, hd]⟩

theorem r15HeapKRoot_some_sound {H : r15HeapStore} (hH : r15HeapOK H)
    {a r : Nat} (h : r15HeapKRoot H a = some (some r)) :
    ∃ v, r15HeapExpand H a = some (.fork .leaf v) ∧ r15HeapExpand H r = some v := by
  change ((r15HeapLookup H a).bind (fun c =>
    match c with
    | .fork u v => (r15HeapLookup H u).bind (fun d =>
        match d with
        | .leaf => some (some v)
        | _ => some none)
    | _ => some none)) = some (some r) at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  cases c with
  | leaf => cases h
  | stem u => cases h
  | fork u v =>
    change ((r15HeapLookup H u).bind (fun d =>
      match d with
      | .leaf => some (some v)
      | _ => some none)) = some (some r) at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    cases d with
    | stem w => cases h
    | fork w z => cases h
    | leaf =>
      have er : v = r := Option.some.inj (Option.some.inj h)
      subst r
      have hu := (r15HeapRead_leaf_iff hH u).1 hd
      have hv := (r15HeapExpand_lookup hH hc).1
      have huv : u < H.length ∧ v < H.length := by simpa [r15HeapCell_valid] using hv
      obtain ⟨w, hw⟩ := r15HeapExpand_total H hH v huv.2
      exact ⟨w, (r15HeapRead_fork_iff hH a .leaf w).2 ⟨u, v, hc, hu, hw⟩, hw⟩

theorem r15HeapKRoot_none_nonliteral {H : r15HeapStore} (hH : r15HeapOK H)
    {a : Nat} (h : r15HeapKRoot H a = some none) :
    ∀ v, r15HeapExpand H a ≠ some (.fork .leaf v) := by
  intro v hv
  obtain ⟨u, w, hc, hu, _⟩ := (r15HeapRead_fork_iff hH a .leaf v).1 hv
  have hl := (r15HeapRead_leaf_iff hH u).2 hu
  simp [r15HeapKRoot, hc, hl] at h

theorem r15HeapKRoot_none_iff {H : r15HeapStore} (hH : r15HeapOK H)
    {a : Nat} {t : Tree} (ha : r15HeapExpand H a = some t) :
    r15HeapKRoot H a = some none ↔ ∀ v, t ≠ .fork .leaf v := by
  constructor
  · intro hn v ht
    subst t
    exact r15HeapKRoot_none_nonliteral hH hn v ha
  · intro hn
    obtain ⟨q, hq⟩ := r15HeapKRoot_total hH ha
    cases q with
    | none => exact hq
    | some r =>
      obtain ⟨v, hv, _⟩ := r15HeapKRoot_some_sound hH hq
      exact (hn v (Option.some.inj (ha.symm.trans hv))).elim

theorem r15HeapKRoot_some_iff {H : r15HeapStore} (hH : r15HeapOK H)
    (hcan : r15HeapCanonical H) {a r : Nat} {t : Tree}
    (ha : r15HeapExpand H a = some t) :
    r15HeapKRoot H a = some (some r) ↔
      ∃ v, t = .fork .leaf v ∧ r15HeapExpand H r = some v := by
  constructor
  · intro h
    obtain ⟨v, hv, hr⟩ := r15HeapKRoot_some_sound hH h
    exact ⟨v, Option.some.inj (ha.symm.trans hv), hr⟩
  · rintro ⟨v, ht, hr⟩
    obtain ⟨q, hq⟩ := r15HeapKRoot_total hH ha
    cases q with
    | none => exact ((r15HeapKRoot_none_iff hH ha).1 hq v ht).elim
    | some s =>
      obtain ⟨w, hw, hs⟩ := r15HeapKRoot_some_sound hH hq
      have et : t = .fork .leaf w := Option.some.inj (ha.symm.trans hw)
      have ev : v = w := by rw [ht] at et; cases et; rfl
      subst w
      have er := hcan r s v hr hs
      simpa only [er] using hq

theorem r15HeapKRootM_spec {S T : r15HeapMachine} {a : Nat} {q : Option Nat}
    (h : r15HeapKRootM a S = some (q, T)) :
    r15HeapKRoot S.store a = some q ∧ r15HeapStable S T := by
  change (r15HeapReadM a >>= (fun c =>
    match c with
    | .fork u v => r15HeapReadM u >>= (fun d =>
        match d with
        | .leaf => pure (some v)
        | _ => pure none)
    | _ => pure none)) S = some (q, T) at h
  obtain ⟨c, S1, h1, h⟩ := (r15HeapBind_iff _ _ _ _ _).1 h
  obtain ⟨hc, hs1⟩ := r15HeapReadM_spec h1
  cases c with
  | leaf =>
    change (pure none : r15HeapM (Option Nat)) S1 = some (q, T) at h
    obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact ⟨by simp [r15HeapKRoot, hc], hs1⟩
  | stem u =>
    change (pure none : r15HeapM (Option Nat)) S1 = some (q, T) at h
    obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact ⟨by simp [r15HeapKRoot, hc], hs1⟩
  | fork u v =>
    change (r15HeapReadM u >>= (fun d =>
      match d with
      | .leaf => pure (some v)
      | _ => pure none)) S1 = some (q, T) at h
    obtain ⟨d, S2, h2, h⟩ := (r15HeapBind_iff _ _ _ _ _).1 h
    obtain ⟨hd, hs2⟩ := r15HeapReadM_spec h2
    have hd' : r15HeapLookup S.store u = some d := by simpa only [hs1.1] using hd
    cases d with
    | leaf =>
      change (pure (some v) : r15HeapM (Option Nat)) S2 = some (q, T) at h
      obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      exact ⟨by simp [r15HeapKRoot, hc, hd'], r15HeapStable_trans hs1 hs2⟩
    | stem w =>
      change (pure none : r15HeapM (Option Nat)) S2 = some (q, T) at h
      obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      exact ⟨by simp [r15HeapKRoot, hc, hd'], r15HeapStable_trans hs1 hs2⟩
    | fork w z =>
      change (pure none : r15HeapM (Option Nat)) S2 = some (q, T) at h
      obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      exact ⟨by simp [r15HeapKRoot, hc, hd'], r15HeapStable_trans hs1 hs2⟩

theorem r15HeapKRootM_exists {S : r15HeapMachine} {a : Nat} {q : Option Nat}
    (h : r15HeapKRoot S.store a = some q) :
    ∃ T, r15HeapKRootM a S = some (q, T) := by
  change ((r15HeapLookup S.store a).bind (fun c =>
    match c with
    | .fork u v => (r15HeapLookup S.store u).bind (fun d =>
        match d with
        | .leaf => some (some v)
        | _ => some none)
    | _ => some none)) = some q at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨S1, h1⟩ := r15HeapReadM_exists hc
  have hs1 := (r15HeapReadM_spec h1).2
  let inspect : r15HeapCell → r15HeapM (Option Nat) := fun c =>
    match c with
    | .fork u v => r15HeapReadM u >>= (fun d =>
        match d with
        | .leaf => pure (some v)
        | _ => pure none)
    | _ => pure none
  have hstart : r15HeapKRootM a S = inspect c S1 := by
    change ((r15HeapReadM a S).bind (fun z =>
      inspect z.1 z.2)) = _
    rw [h1]
    rfl
  cases c with
  | leaf =>
    have hq : none = q := Option.some.inj h
    subst q
    exact ⟨S1, hstart⟩
  | stem u =>
    have hq : none = q := Option.some.inj h
    subst q
    exact ⟨S1, hstart⟩
  | fork u v =>
    let finish : r15HeapCell → r15HeapM (Option Nat) := fun cell =>
      match cell with
      | .leaf => pure (some v)
      | _ => pure none
    change ((r15HeapLookup S.store u).bind (fun d =>
      match d with
      | .leaf => some (some v)
      | _ => some none)) = some q at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    have hd' : r15HeapLookup S1.store u = some d := by simpa only [hs1.1] using hd
    obtain ⟨S2, h2⟩ := r15HeapReadM_exists hd'
    have hfinish : inspect (.fork u v) S1 = finish d S2 := by
      change (r15HeapReadM u S1).bind (fun z => finish z.1 z.2) = _
      calc
        _ = (some (d, S2)).bind (fun z => finish z.1 z.2) :=
          congrArg (fun input : Option (r15HeapCell × r15HeapMachine) =>
            input.bind (fun z => finish z.1 z.2)) h2
        _ = finish d S2 := rfl
    cases d with
    | leaf =>
      have hq : some v = q := Option.some.inj h
      subst q
      exact ⟨S2, hstart.trans hfinish⟩
    | stem w =>
      have hq : none = q := Option.some.inj h
      subst q
      exact ⟨S2, hstart.trans hfinish⟩
    | fork w z =>
      have hq : none = q := Option.some.inj h
      subst q
      exact ⟨S2, hstart.trans hfinish⟩

theorem r15HeapLookup_stem_values {H : r15HeapStore} (hH : r15HeapOK H)
    {a u : Nat} (h : r15HeapLookup H a = some (.stem u)) :
    ∃ t, r15HeapExpand H u = some t ∧ r15HeapExpand H a = some (.stem t) := by
  have hc := (r15HeapExpand_lookup hH h).1
  have hu : u < H.length := by simpa [r15HeapCell_valid] using hc
  obtain ⟨t, ht⟩ := r15HeapExpand_total H hH u hu
  exact ⟨t, ht, (r15HeapRead_stem_iff hH a t).2 ⟨u, h, ht⟩⟩

theorem r15HeapLookup_fork_values {H : r15HeapStore} (hH : r15HeapOK H)
    {a u v : Nat} (h : r15HeapLookup H a = some (.fork u v)) :
    ∃ t s, r15HeapExpand H u = some t ∧ r15HeapExpand H v = some s ∧
      r15HeapExpand H a = some (.fork t s) := by
  have hc := (r15HeapExpand_lookup hH h).1
  have huv : u < H.length ∧ v < H.length := by simpa [r15HeapCell_valid] using hc
  obtain ⟨t, ht⟩ := r15HeapExpand_total H hH u huv.1
  obtain ⟨s, hs⟩ := r15HeapExpand_total H hH v huv.2
  exact ⟨t, s, ht, hs, (r15HeapRead_fork_iff hH a t s).2 ⟨u, v, h, ht, hs⟩⟩

end Tree
end TreeCalculus
