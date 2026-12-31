/-+# Chronological storage flow of successful actual executions

The payload counts every allocated constructor cell and every retained memo
occurrence in the existing unary-word representation. Temporary credits track
the actual frame/hold/arena events. Incoming history is preserved, not treated
as a validated past execution. All statements concern successful Option runs.

Not proved here: physical source/continuation layout or whole-operation cost
adequacy. A valid numerical flow is not by itself that representation theorem.
-/
import TreeCalculus.ReflHeap15Growth

namespace TreeCalculus
namespace Tree

def r15HeapMemo_words : r15HeapMemo → Nat
  | [] => 0
  | (k, r) :: M => r15HeapKey_words k + r + 2 + r15HeapMemo_words M

def r15HeapPayload (S : r15HeapMachine) : Nat :=
  r15HeapStore_words S.store + r15HeapMemo_words S.memo

/-- The extra live baseline is arbitrary and survives every phase. Before
and after are temporary/output credits in addition to the machine payload. -/
def r15HeapFlow (S T : r15HeapMachine) (before after : Nat) : Prop :=
  ∃ es : r15HeapTrace, T.traceRev = es.reverse ++ S.traceRev ∧
    ∀ live, r15HeapTrace_valid (live + r15HeapPayload S + before) es ∧
      r15HeapTrace_final (live + r15HeapPayload S + before) es =
        live + r15HeapPayload T + after

theorem r15HeapFlow_refl (S : r15HeapMachine) (credit : Nat) :
    r15HeapFlow S S credit credit := by
  exact ⟨[], rfl, fun _ => ⟨True.intro, rfl⟩⟩

theorem r15HeapFlow_trans {S T U : r15HeapMachine} {a b c : Nat}
    (h : r15HeapFlow S T a b) (k : r15HeapFlow T U b c) :
    r15HeapFlow S U a c := by
  obtain ⟨xs, hx, hf⟩ := h
  obtain ⟨ys, hy, hg⟩ := k
  refine ⟨xs ++ ys, ?_, ?_⟩
  · simpa only [List.reverse_append, List.append_assoc, hx] using hy
  · intro live
    obtain ⟨hv, he⟩ := hf live
    obtain ⟨kv, ke⟩ := hg live
    constructor
    · apply (r15HeapTrace_valid_append _ _ _).2
      exact ⟨hv, by simpa only [he] using kv⟩
    · rw [r15HeapTrace_final_append, he]
      exact ke

theorem r15HeapFlow_lift {S T : r15HeapMachine} {a b : Nat}
    (h : r15HeapFlow S T a b) (extra : Nat) :
    r15HeapFlow S T (a + extra) (b + extra) := by
  obtain ⟨es, ht, hf⟩ := h
  refine ⟨es, ht, ?_⟩
  intro live
  have he : live + r15HeapPayload S + (a + extra) =
      (live + extra) + r15HeapPayload S + a := by omega
  obtain ⟨hv, hg⟩ := hf (live + extra)
  refine ⟨by simpa only [he] using hv, ?_⟩
  rw [he, hg]
  omega

theorem r15HeapFlow_under {S T : r15HeapMachine} (h : r15HeapFlow S T 0 0)
    (extra : Nat) : r15HeapFlow S T extra extra := by
  simpa only [Nat.zero_add] using r15HeapFlow_lift h extra

theorem r15HeapFlow_update (S : r15HeapMachine) (H : r15HeapStore)
    (M : r15HeapMemo) (d before after : Nat) (e : r15HeapEvent)
    (balance : r15HeapPayload S + before + e.retained =
      r15HeapStore_words H + r15HeapMemo_words M + after + e.released) :
    r15HeapFlow S (r15HeapCharge {S with store := H, memo := M, dispatches := d} e)
      before after := by
  refine ⟨[e], rfl, ?_⟩
  intro live
  change (e.released ≤ live + r15HeapPayload S + before + e.retained ∧ True) ∧
    live + r15HeapPayload S + before + e.retained - e.released =
      live + (r15HeapStore_words H + r15HeapMemo_words M) + after
  exact ⟨⟨by omega, True.intro⟩, by omega⟩

theorem r15HeapPay_flow {S T : r15HeapMachine} {e : r15HeapEvent} {u : Unit}
    {before after : Nat} (balance : before + e.retained = after + e.released)
    (h : r15HeapPay e S = some (u, T)) : r15HeapFlow S T before after := by
  cases h
  apply r15HeapFlow_update
  change r15HeapPayload S + before + e.retained = r15HeapPayload S + after + e.released
  omega

theorem r15HeapRead_flow {S T : r15HeapMachine} {a : Nat} {c : r15HeapCell}
    (h : r15HeapReadM a S = some (c, T)) : r15HeapFlow S T 0 0 := by
  unfold r15HeapReadM at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    apply r15HeapFlow_update
    simp only [r15HeapPayload, Nat.add_zero]

theorem r15HeapIntern_flow {S T : r15HeapMachine} {c : r15HeapCell} {a : Nat}
    (h : r15HeapInternM c S = some (a, T)) : r15HeapFlow S T 0 0 := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    obtain ⟨_, hc⟩ := r15HeapIntern_cases hq
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · apply r15HeapFlow_update
      simp [r15HeapPayload]
    · apply r15HeapFlow_update
      simp [r15HeapPayload, r15HeapStore_words, Nat.add_comm,
        Nat.add_left_comm]

theorem r15HeapMemo_flow {S T : r15HeapMachine} {k : r15HeapKey} {q : Option Nat}
    (h : r15HeapMemoM k S = some (q, T)) : r15HeapFlow S T 0 0 := by
  cases h
  apply r15HeapFlow_update
  simp only [r15HeapPayload, Nat.add_zero]

theorem r15HeapRecord_flow {S T : r15HeapMachine} {k : r15HeapKey}
    {a d : Nat} {u : Unit} (h : r15HeapRecordM k a d S = some (u, T)) :
    r15HeapFlow S T 0 0 := by
  cases h
  apply r15HeapFlow_update
  simp [r15HeapPayload, r15HeapMemo_words, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

theorem r15HeapReturn_flow {S T : r15HeapMachine} {a b r v : Nat}
    (h : r15HeapReturnM a b r S = some (v, T)) :
    r15HeapFlow S T (r15HeapFrame_words a b) 0 := by
  simp only [r15HeapReturnM, r15HeapBind_iff, r15HeapPure_iff] at h
  obtain ⟨u, U, hp, _, rfl⟩ := h
  exact r15HeapPay_flow (by simp) hp

theorem r15HeapKRoot_flow {S T : r15HeapMachine} {a : Nat} {q : Option Nat}
    (h : r15HeapKRootM a S = some (q, T)) : r15HeapFlow S T 0 0 := by
  simp only [r15HeapKRootM, r15HeapBind_iff] at h
  obtain ⟨c, U, h1, h⟩ := h
  have hp := r15HeapRead_flow h1
  cases c with
  | leaf => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp
  | stem a => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp
  | fork a b =>
    simp only [r15HeapBind_iff] at h
    obtain ⟨d, V, h2, h⟩ := h
    have hp2 := r15HeapFlow_trans hp (r15HeapRead_flow h2)
    cases d <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact hp2

theorem r15HeapConsult_flow {S T : r15HeapMachine} {a b : Nat}
    {ca cb : r15HeapCell} {q : r15HeapRequest}
    (h : r15HeapConsultM a b ca cb S = some (q, T)) : r15HeapFlow S T 0 0 := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨v, U, hm, h⟩ := h
  have hp := r15HeapMemo_flow hm
  cases v <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact hp

theorem r15HeapPrepare_flow {S T : r15HeapMachine} {p : Pos}
    {a b : Nat} {q : r15HeapRequest} (h : r15HeapPrepareM p a b S = some (q, T)) :
    r15HeapFlow S T 0 (r15HeapFrame_words a b) := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨pu, S0, h0, ca, S1, h1, cb, S2, h2, lit, S3, h3, h⟩ := h
  have hp0 : r15HeapFlow S S0 0 (r15HeapFrame_words a b) :=
    r15HeapPay_flow (by simp) h0
  have hp1 := r15HeapFlow_trans hp0 (r15HeapFlow_under (r15HeapRead_flow h1) _)
  have hp2 := r15HeapFlow_trans hp1 (r15HeapFlow_under (r15HeapRead_flow h2) _)
  have hp3 := r15HeapFlow_trans hp2 (r15HeapFlow_under (r15HeapKRoot_flow h3) _)
  have finish (h : r15HeapConsultM a b ca cb S3 = some (q, T)) :
      r15HeapFlow S T 0 (r15HeapFrame_words a b) :=
    r15HeapFlow_trans hp3 (r15HeapFlow_under (r15HeapConsult_flow h) _)
  cases p with
  | app => cases lit <;> exact finish h
  | branch =>
    cases lit with
    | none => exact finish h
    | some a => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp3

def r15HeapGoFlow (go : Pos → Nat → Nat → r15HeapM Nat) : Prop :=
  ∀ p S T a b r, go p a b S = some (r, T) → r15HeapFlow S T 0 0

theorem r15HeapSCombine_flow (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgo : r15HeapGoFlow go) {S T : r15HeapMachine} {xz y b r : Nat}
    (h : r15HeapSCombineM go xz y b S = some (r, T)) : r15HeapFlow S T 0 0 := by
  simp only [r15HeapSCombineM, r15HeapBind_iff] at h
  obtain ⟨q, U, hK, h⟩ := h
  have hp := r15HeapKRoot_flow hK
  cases q with
  | some w => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp
  | none =>
    simp only [r15HeapBind_iff, r15HeapPure_iff] at h
    obtain ⟨yz, A, h1, unit1, B, hhold, rr, C, h2, unit2, D, hdrop, rfl, rfl⟩ := h
    have h1P := hgo .branch U A y b yz h1
    have hh : r15HeapFlow A B 0 (yz + 1) := r15HeapPay_flow (by simp) hhold
    have h2P := r15HeapFlow_under (hgo .app B C xz yz rr h2) (yz + 1)
    have hd : r15HeapFlow C D (yz + 1) 0 := r15HeapPay_flow (by simp) hdrop
    exact r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans hp h1P) hh) h2P) hd

theorem r15HeapBody_flow (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgo : r15HeapGoFlow go) {S T : r15HeapMachine} {ca cb : r15HeapCell}
    {b r d : Nat} (h : r15HeapBodyM go ca cb b S = some ((r, d), T)) :
    r15HeapFlow S T 0 0 := by
  cases ca with
  | leaf =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    exact r15HeapIntern_flow hi
  | stem u =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    exact r15HeapIntern_flow hi
  | fork u v =>
    simp only [r15HeapBodyM, r15HeapBind_iff] at h
    obtain ⟨cu, U, hread, h⟩ := h
    have hp := r15HeapRead_flow hread
    cases cu with
    | leaf =>
      have he := (r15HeapPure_iff _ _ _ _).1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact hp
    | stem x =>
      simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
      obtain ⟨xz, A, h1, unit1, B, hhold, rr, C, hcombine,
        unit2, D, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
      have h1P := hgo .branch U A x b xz h1
      have hh : r15HeapFlow A B 0 (xz + 1) := r15HeapPay_flow (by simp) hhold
      have hc := r15HeapFlow_under (r15HeapSCombine_flow go hgo hcombine) (xz + 1)
      have hd : r15HeapFlow C D (xz + 1) 0 := r15HeapPay_flow (by simp) hdrop
      exact r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans hp h1P) hh) hc) hd
    | fork w x =>
      cases cb with
      | leaf =>
        have he := (r15HeapPure_iff _ _ _ _).1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact hp
      | stem z =>
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨rr, A, h1, ⟨rfl, rfl⟩, rfl⟩ := h
        exact r15HeapFlow_trans hp (hgo .app U A x z rr h1)
      | fork z t =>
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨yz, A1, h1, unit1, B1, hhold, rr, A2, h2,
          unit2, B2, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
        have h1P := hgo .app U A1 v z yz h1
        have hh : r15HeapFlow A1 B1 0 (yz + 1) := r15HeapPay_flow (by simp) hhold
        have h2P := r15HeapFlow_under (hgo .app B1 A2 yz t rr h2) (yz + 1)
        have hd : r15HeapFlow A2 B2 (yz + 1) 0 := r15HeapPay_flow (by simp) hdrop
        exact r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans hp h1P) hh) h2P) hd

theorem r15HeapEval_flow (fuel : Nat) : r15HeapGoFlow (r15HeapEval fuel) := by
  induction fuel with
  | zero => intro p S T a b r h; cases h
  | succ fuel ih =>
    intro p S T a b r h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨q, U, hprep, h⟩ := h
    have hp := r15HeapPrepare_flow hprep
    cases q with
    | answer rr => exact r15HeapFlow_trans hp (r15HeapReturn_flow h)
    | dispatch ca cb =>
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, d⟩, V, hbody, unit, W, hrecord, hreturn⟩ := h
      have hb := r15HeapFlow_under (r15HeapBody_flow (r15HeapEval fuel) ih hbody) (r15HeapFrame_words a b)
      have hr := r15HeapFlow_under (r15HeapRecord_flow hrecord) (r15HeapFrame_words a b)
      exact r15HeapFlow_trans (r15HeapFlow_trans (r15HeapFlow_trans hp hb) hr)
        (r15HeapReturn_flow hreturn)

theorem r15HeapEncode_flow (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncode t S = some (a, T)) : r15HeapFlow S T 0 0 := by
  induction t generalizing S T a with
  | leaf => exact r15HeapIntern_flow h
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨u, U, h1, h2⟩ := h
    exact r15HeapFlow_trans (ih h1) (r15HeapIntern_flow h2)
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨x, U, h1, y, V, h2, h3⟩ := h
    exact r15HeapFlow_trans (r15HeapFlow_trans (iht h1) (ihu h2)) (r15HeapIntern_flow h3)

theorem r15HeapEncodePaid_flow (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncodePaid t S = some (a, T)) : r15HeapFlow S T 0 0 := by
  let arena := (S.store.length + t.size + 1 + 3) * t.size
  let P := r15HeapCharge S
    { steps := t.size + arena + 1, allocated := arena, retained := arena, workspace := t.size + 1 }
  change (match r15HeapEncode t P with
    | none => none
    | some (x, U) => some (x, r15HeapCharge U
        { steps := arena + x + 2, released := arena, workspace := x + 1 })) = some (a, T) at h
  cases he : r15HeapEncode t P with
  | none => rw [he] at h; cases h
  | some pair =>
    obtain ⟨x, U⟩ := pair
    rw [he] at h
    cases h
    have hp : r15HeapFlow S P 0 arena := by
      apply r15HeapFlow_update
      simp [r15HeapPayload]
    have hi := r15HeapFlow_under (r15HeapEncode_flow t he) arena
    have ht : r15HeapFlow U
        (r15HeapCharge U
          { steps := arena + a + 2, released := arena, workspace := a + 1 }) arena 0 := by
      apply r15HeapFlow_update
      simp [r15HeapPayload]
    exact r15HeapFlow_trans (r15HeapFlow_trans hp hi) ht

theorem r15HeapDeliverGraph_flow {S T : r15HeapMachine} {a : Nat}
    {out : List r15HeapWire} (h : r15HeapDeliverGraphM a S = some (out, T)) :
    r15HeapFlow S T 0 out.length := by
  unfold r15HeapDeliverGraphM at h
  split at h
  · cases h
    apply r15HeapFlow_update
    simp [r15HeapPayload]
  · cases h

end Tree
end TreeCalculus
