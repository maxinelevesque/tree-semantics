/-+# Constructor growth and actual new-event counts

The induction below follows successful executions of the original evaluator,
including zero-dispatch inserts, literal priority and the computed S shortcut.
It needs no restriction on the incoming ghost history or dispatch counter.
`Progress` is a proved postcondition, not a runtime field or input assumption.

Not proved here: an operation/representation adequacy theorem, polynomial
charge sums, physical peak, or a paid account of failed Option computations.
-/
import TreeCalculus.ReflHeap15Fixed

namespace TreeCalculus
namespace Tree

/-- Only the newly executed chronological events are measured. -/
def r15HeapProgress (S T : r15HeapMachine) (cells rows events : Nat) : Prop :=
  S.store.length ≤ T.store.length ∧ T.store.length ≤ S.store.length + cells ∧
  S.memo.length ≤ T.memo.length ∧ T.memo.length ≤ S.memo.length + rows ∧
  ∃ es : r15HeapTrace, T.traceRev = es.reverse ++ S.traceRev ∧
    es.length ≤ events ∧ ∀ e ∈ es, e.retained ≤ e.allocated

theorem r15HeapProgress_refl (S : r15HeapMachine) : r15HeapProgress S S 0 0 0 := by
  exact ⟨by omega, by omega, by omega, by omega, [], rfl, by simp,
    by simp⟩

theorem r15HeapProgress_mono {S T : r15HeapMachine} {c r e C R E : Nat}
    (h : r15HeapProgress S T c r e) (hc : c ≤ C) (hr : r ≤ R) (he : e ≤ E) :
    r15HeapProgress S T C R E := by
  obtain ⟨h0, h1, h2, h3, es, ht, hn, ha⟩ := h
  exact ⟨h0, by omega, h2, by omega, es, ht, by omega, ha⟩

theorem r15HeapProgress_trans {S T U : r15HeapMachine} {c r e d s f : Nat}
    (h : r15HeapProgress S T c r e) (k : r15HeapProgress T U d s f) :
    r15HeapProgress S U (c + d) (r + s) (e + f) := by
  obtain ⟨h0, h1, h2, h3, xs, hx, hxn, hxa⟩ := h
  obtain ⟨k0, k1, k2, k3, ys, hy, hyn, hya⟩ := k
  refine ⟨by omega, by omega, by omega, by omega, xs ++ ys, ?_, ?_, ?_⟩
  · simp only [List.reverse_append, List.append_assoc, hx] at hy ⊢
    exact hy
  · simp only [List.length_append]; omega
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hxa z hz
    · exact hya z hz

theorem r15HeapProgress_update (S : r15HeapMachine) (H : r15HeapStore)
    (M : r15HeapMemo) (d c r : Nat) (e : r15HeapEvent)
    (h0 : S.store.length ≤ H.length) (h1 : H.length ≤ S.store.length + c)
    (h2 : S.memo.length ≤ M.length) (h3 : M.length ≤ S.memo.length + r)
    (ha : e.retained ≤ e.allocated) :
    r15HeapProgress S (r15HeapCharge {S with store := H, memo := M, dispatches := d} e)
      c r 1 := by
  refine ⟨h0, h1, h2, h3, [e], rfl, by simp, ?_⟩
  intro f hf
  have ef : f = e := by simpa only [List.mem_singleton] using hf
  subst f
  exact ha

theorem r15HeapPay_progress {S T : r15HeapMachine} {e : r15HeapEvent} {u : Unit}
    (ha : e.retained ≤ e.allocated) (h : r15HeapPay e S = some (u, T)) :
    r15HeapProgress S T 0 0 1 := by
  cases h
  exact r15HeapProgress_update S S.store S.memo S.dispatches 0 0 e
    (by omega) (by omega) (by omega) (by omega) ha

theorem r15HeapRead_progress {S T : r15HeapMachine} {a : Nat} {c : r15HeapCell}
    (h : r15HeapReadM a S = some (c, T)) : r15HeapProgress S T 0 0 1 := by
  unfold r15HeapReadM at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact r15HeapProgress_update _ _ _ _ 0 0 _
      (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)

theorem r15HeapIntern_progress {S T : r15HeapMachine} {c : r15HeapCell} {a : Nat}
    (h : r15HeapInternM c S = some (a, T)) : r15HeapProgress S T 1 0 1 := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    obtain ⟨_, hc⟩ := r15HeapIntern_cases hq
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact r15HeapProgress_update _ _ _ _ 1 0 _
        (by change S.store.length ≤ S.store.length; exact Nat.le_refl _)
        (by change S.store.length ≤ S.store.length + 1; exact Nat.le_add_right _ _)
        (by omega) (by omega) (Nat.le_refl _)
    · exact r15HeapProgress_update _ _ _ _ 1 0 _
        (by simp) (by simp) (by omega) (by omega) (Nat.le_refl _)

theorem r15HeapMemo_progress {S T : r15HeapMachine} {k : r15HeapKey} {q : Option Nat}
    (h : r15HeapMemoM k S = some (q, T)) : r15HeapProgress S T 0 0 1 := by
  cases h
  exact r15HeapProgress_update _ _ _ _ 0 0 _
    (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)

theorem r15HeapRecord_progress {S T : r15HeapMachine} {k : r15HeapKey}
    {a d : Nat} {u : Unit} (h : r15HeapRecordM k a d S = some (u, T)) :
    r15HeapProgress S T 0 1 1 ∧ T.dispatches = S.dispatches + d := by
  cases h
  exact ⟨r15HeapProgress_update _ _ _ _ 0 1 _
    (by omega) (by omega) (by simp) (by simp) (Nat.le_refl _), rfl⟩

theorem r15HeapReturn_progress {S T : r15HeapMachine} {a b r v : Nat}
    (h : r15HeapReturnM a b r S = some (v, T)) : r15HeapProgress S T 0 0 1 := by
  simp only [r15HeapReturnM, r15HeapBind_iff, r15HeapPure_iff] at h
  obtain ⟨u, U, hp, _, rfl⟩ := h
  exact r15HeapPay_progress (Nat.le_refl _) hp

theorem r15HeapKRoot_progress {S T : r15HeapMachine} {a : Nat} {q : Option Nat}
    (h : r15HeapKRootM a S = some (q, T)) : r15HeapProgress S T 0 0 2 := by
  simp only [r15HeapKRootM, r15HeapBind_iff] at h
  obtain ⟨c, U, h1, h⟩ := h
  have hp := r15HeapRead_progress h1
  cases c with
  | leaf =>
    obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact r15HeapProgress_mono hp (by omega) (by omega) (by omega)
  | stem a =>
    obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact r15HeapProgress_mono hp (by omega) (by omega) (by omega)
  | fork a b =>
    simp only [r15HeapBind_iff] at h
    obtain ⟨d, V, h2, h⟩ := h
    have hp2 := r15HeapProgress_trans hp (r15HeapRead_progress h2)
    cases d <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;>
      exact r15HeapProgress_mono hp2 (by omega) (by omega) (by omega)

theorem r15HeapConsult_progress {S T : r15HeapMachine} {a b : Nat}
    {ca cb : r15HeapCell} {q : r15HeapRequest}
    (h : r15HeapConsultM a b ca cb S = some (q, T)) :
    r15HeapProgress S T 0 0 1 ∧ r15HeapStable S T := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨v, U, hm, h⟩ := h
  have hp := r15HeapMemo_progress hm
  have hs := (r15HeapMemoM_spec hm).2
  cases v <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact ⟨hp, hs⟩

theorem r15HeapPrepare_progress {S T : r15HeapMachine} {p : Pos}
    {a b : Nat} {q : r15HeapRequest} (h : r15HeapPrepareM p a b S = some (q, T)) :
    r15HeapProgress S T 0 0 6 ∧ r15HeapStable S T := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨pu, S0, h0, ca, S1, h1, cb, S2, h2, lit, S3, h3, h⟩ := h
  have hp0 := r15HeapPay_progress (Nat.le_refl _) h0
  have hp1 := r15HeapProgress_trans hp0 (r15HeapRead_progress h1)
  have hp2 := r15HeapProgress_trans hp1 (r15HeapRead_progress h2)
  have hp3 := r15HeapProgress_trans hp2 (r15HeapKRoot_progress h3)
  have hs := r15HeapStable_trans (r15HeapPush_spec h0)
    (r15HeapStable_trans (r15HeapReadM_spec h1).2
      (r15HeapStable_trans (r15HeapReadM_spec h2).2 (r15HeapKRootM_spec h3).2))
  have finish (h : r15HeapConsultM a b ca cb S3 = some (q, T)) :
      r15HeapProgress S T 0 0 6 ∧ r15HeapStable S T := by
    obtain ⟨hp4, hs4⟩ := r15HeapConsult_progress h
    exact ⟨r15HeapProgress_mono (r15HeapProgress_trans hp3 hp4)
      (by omega) (by omega) (by omega), r15HeapStable_trans hs hs4⟩
  cases p with
  | app => cases lit <;> exact finish h
  | branch =>
    cases lit with
    | none => exact finish h
    | some a =>
      obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      exact ⟨r15HeapProgress_mono hp3 (by omega) (by omega) (by omega), hs⟩

/-- Callback postcondition, discharged for the actual evaluator by induction. -/
def r15HeapGoGrowth (go : Pos → Nat → Nat → r15HeapM Nat) : Prop :=
  ∀ p S T a b r, go p a b S = some (r, T) →
    ∃ n calls, T.dispatches = S.dispatches + n ∧ calls ≤ 3 * n + 1 ∧
      r15HeapProgress S T calls calls (16 * calls)

/-- The outer frame/record/return are not in this body. `k` counts only
recursive calls, whereas the extra constructor allowance belongs to the
current leaf/stem call. No semantic determinism identifies concrete states. -/
theorem r15HeapBody_growth (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgo : r15HeapGoGrowth go) {S T : r15HeapMachine} {ca cb : r15HeapCell}
    {b r d : Nat} (h : r15HeapBodyM go ca cb b S = some ((r, d), T)) :
    ∃ n k, T.dispatches = S.dispatches + n ∧ k ≤ 3 * (n + d) ∧
      r15HeapProgress S T (k + 1) k (16 * k + 7) := by
  cases ca with
  | leaf =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    have hf := r15HeapInternM_fields hi
    exact ⟨0, 0, by simpa using hf.2, by omega,
      r15HeapProgress_mono (r15HeapIntern_progress hi) (by omega) (by omega) (by omega)⟩
  | stem u =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    have hf := r15HeapInternM_fields hi
    exact ⟨0, 0, by simpa using hf.2, by omega,
      r15HeapProgress_mono (r15HeapIntern_progress hi) (by omega) (by omega) (by omega)⟩
  | fork u v =>
    simp only [r15HeapBodyM, r15HeapBind_iff] at h
    obtain ⟨cu, U, hread, h⟩ := h
    have hreadP := r15HeapRead_progress hread
    have hreadC := (r15HeapReadM_spec hread).2.2.2
    cases cu with
    | leaf =>
      have he := (r15HeapPure_iff _ _ _ _).1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact ⟨0, 0, by simpa using hreadC, by omega,
        r15HeapProgress_mono hreadP (by omega) (by omega) (by omega)⟩
    | stem x =>
      simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
      obtain ⟨xz, A, h1, unit1, B, hhold, rr, C, hcombine,
        unit2, D, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨n1, c1, hc1, hb1, hp1⟩ := hgo .branch U A x b xz h1
      have hholdP := r15HeapPay_progress (by exact Nat.le_refl _) hhold
      have hholdC := (r15HeapHold_spec hhold).2.2
      have hdropP := r15HeapPay_progress (by exact Nat.le_refl _) hdrop
      have hdropC := (r15HeapDrop_spec hdrop).2.2
      simp only [r15HeapSCombineM, r15HeapBind_iff] at hcombine
      obtain ⟨lit, K, hklit, hcombine⟩ := hcombine
      have hKP := r15HeapKRoot_progress hklit
      have hKC := (r15HeapKRootM_spec hklit).2.2.2
      have hSK := r15HeapProgress_trans
        (r15HeapProgress_trans (r15HeapProgress_trans hreadP hp1) hholdP) hKP
      cases lit with
      | some w =>
        obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 hcombine
        refine ⟨n1, c1, by omega, by omega, ?_⟩
        exact r15HeapProgress_mono (r15HeapProgress_trans hSK hdropP)
          (by omega) (by omega) (by omega)
      | none =>
        simp only [r15HeapBind_iff, r15HeapPure_iff] at hcombine
        obtain ⟨yz, A2, h2, holdUnit, B2, hhold2, r3, A3, h3,
          dropUnit, B3, hdrop2, rfl, rfl⟩ := hcombine
        obtain ⟨n2, c2, hc2, hb2, hp2⟩ := hgo .branch K A2 v b yz h2
        obtain ⟨n3, c3, hc3, hb3, hp3⟩ := hgo .app B2 A3 xz yz r3 h3
        have hhold2P := r15HeapPay_progress (by exact Nat.le_refl _) hhold2
        have hhold2C := (r15HeapHold_spec hhold2).2.2
        have hdrop2P := r15HeapPay_progress (by exact Nat.le_refl _) hdrop2
        have hdrop2C := (r15HeapDrop_spec hdrop2).2.2
        refine ⟨n1 + n2 + n3, c1 + c2 + c3, by omega, by omega, ?_⟩
        have hp := r15HeapProgress_trans
          (r15HeapProgress_trans
            (r15HeapProgress_trans
              (r15HeapProgress_trans
                (r15HeapProgress_trans hSK hp2) hhold2P) hp3) hdrop2P) hdropP
        exact r15HeapProgress_mono hp (by omega) (by omega) (by omega)
    | fork w x =>
      cases cb with
      | leaf =>
        have he := (r15HeapPure_iff _ _ _ _).1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨0, 0, by simpa using hreadC, by omega,
          r15HeapProgress_mono hreadP (by omega) (by omega) (by omega)⟩
      | stem z =>
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨rr, A, h1, ⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨n1, c1, hc1, hb1, hp1⟩ := hgo .app U A x z rr h1
        exact ⟨n1, c1, by omega, by omega,
          r15HeapProgress_mono (r15HeapProgress_trans hreadP hp1)
            (by omega) (by omega) (by omega)⟩
      | fork z t =>
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨yz, A1, h1, holdUnit, B1, hhold, rr, A2, h2,
          dropUnit, B2, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨n1, c1, hc1, hb1, hp1⟩ := hgo .app U A1 v z yz h1
        obtain ⟨n2, c2, hc2, hb2, hp2⟩ := hgo .app B1 A2 yz t rr h2
        have hholdP := r15HeapPay_progress (by exact Nat.le_refl _) hhold
        have hholdC := (r15HeapHold_spec hhold).2.2
        have hdropP := r15HeapPay_progress (by exact Nat.le_refl _) hdrop
        have hdropC := (r15HeapDrop_spec hdrop).2.2
        refine ⟨n1 + n2, c1 + c2, by omega, by omega, ?_⟩
        have hp := r15HeapProgress_trans
          (r15HeapProgress_trans
            (r15HeapProgress_trans (r15HeapProgress_trans hreadP hp1) hholdP) hp2) hdropP
        exact r15HeapProgress_mono hp (by omega) (by omega) (by omega)

/-- Counts every actual recursive call, not only positive dispatches. -/
theorem r15HeapEval_growth (fuel : Nat) : r15HeapGoGrowth (r15HeapEval fuel) := by
  induction fuel with
  | zero => intro p S T a b r h; cases h
  | succ fuel ih =>
    intro p S T a b r h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨q, U, hprep, h⟩ := h
    obtain ⟨hprepP, hprepS⟩ := r15HeapPrepare_progress hprep
    have hprepC := hprepS.2.2
    cases q with
    | answer rr =>
      have hreturnP := r15HeapReturn_progress h
      have hreturnC := (r15HeapReturn_spec h).2.2.2
      exact ⟨0, 1, by omega, by omega,
        r15HeapProgress_mono (r15HeapProgress_trans hprepP hreturnP)
          (by omega) (by omega) (by omega)⟩
    | dispatch ca cb =>
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, d⟩, V, hbody, recordUnit, W, hrecord, hreturn⟩ := h
      obtain ⟨n, k, hbodyC, hk, hbodyP⟩ := r15HeapBody_growth (r15HeapEval fuel) ih hbody
      obtain ⟨hrecordP, hrecordC⟩ := r15HeapRecord_progress hrecord
      have hreturnP := r15HeapReturn_progress hreturn
      have hreturnC := (r15HeapReturn_spec hreturn).2.2.2
      refine ⟨n + d, k + 1, by omega, by omega, ?_⟩
      have hp := r15HeapProgress_trans
        (r15HeapProgress_trans (r15HeapProgress_trans hprepP hbodyP) hrecordP) hreturnP
      exact r15HeapProgress_mono hp (by omega) (by omega) (by omega)

/-- Explicit dispatch-difference form, with arbitrary initial machine state. -/
theorem r15HeapEval_progress {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {a b r n : Nat} (h : r15HeapEval fuel p a b S = some (r, T))
    (hc : T.dispatches = S.dispatches + n) :
    r15HeapProgress S T (3 * n + 1) (3 * n + 1) (16 * (3 * n + 1)) := by
  obtain ⟨k, calls, hk, hb, hp⟩ := r15HeapEval_growth fuel p S T a b r h
  have en : k = n := by omega
  subst k
  exact r15HeapProgress_mono hp hb hb (Nat.mul_le_mul_left 16 hb)

end Tree
end TreeCalculus
