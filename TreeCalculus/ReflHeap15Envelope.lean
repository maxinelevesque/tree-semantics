/-
# Uniform envelopes for the actual primitive charge events

Bounds here concern the charges computed by the accepted executable routines,
not elapsed Lean time. The final-store/memo parameters grow monotonically, so
sequential composition retains the same actual chronological event delta.

Not proved here: a physical implementation's operation/representation
adequacy. That obligation is distinct from bounding these computed charges.
-/
import TreeCalculus.ReflHeap15Polynomial

namespace TreeCalculus
namespace Tree

def r15HeapEventLimit (source cells rows : Nat) : Nat :=
  100 * (source + cells + rows + 1) ^ 4

def r15HeapEventEnvelope (source cells rows : Nat) (e : r15HeapEvent) : Prop :=
  e.steps ≤ r15HeapEventLimit source cells rows ∧
  e.allocated ≤ r15HeapEventLimit source cells rows ∧
  e.workspace ≤ r15HeapEventLimit source cells rows

theorem r15HeapLimit_mono {s q l S Q L : Nat} (hs : s ≤ S) (hq : q ≤ Q) (hl : l ≤ L) :
    r15HeapEventLimit s q l ≤ r15HeapEventLimit S Q L := by
  exact Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 4)

theorem r15HeapLimit_linear {s q l a : Nat}
    (h : a ≤ 100 * (s + q + l + 1)) : a ≤ r15HeapEventLimit s q l := by
  have hp : 0 < s + q + l + 1 := by omega
  have he : (s + q + l + 1) ≤ (s + q + l + 1) ^ 4 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)
  exact Nat.le_trans h (Nat.mul_le_mul_left 100 he)

theorem r15HeapLimit_quadratic {s q l a : Nat}
    (h : a ≤ 100 * (s + q + l + 1) ^ 2) : a ≤ r15HeapEventLimit s q l := by
  exact Nat.le_trans h (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_right (by omega : 0 < s + q + l + 1) (by decide : 2 ≤ 4)))

theorem r15HeapLimit_product {s q l a b : Nat}
    (ha : a ≤ s + q + l + 1) (hb : b ≤ 100 * (s + q + l + 1)) :
    a * b ≤ r15HeapEventLimit s q l := by
  apply r15HeapLimit_quadratic
  calc
    _ ≤ (s + q + l + 1) * (100 * (s + q + l + 1)) := Nat.mul_le_mul ha hb
    _ = 100 * (s + q + l + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl

theorem r15HeapEventEnvelope_mono {s q l S Q L : Nat} {e : r15HeapEvent}
    (h : r15HeapEventEnvelope s q l e) (hs : s ≤ S) (hq : q ≤ Q) (hl : l ≤ L) :
    r15HeapEventEnvelope S Q L e := by
  have hm := r15HeapLimit_mono hs hq hl
  exact ⟨Nat.le_trans h.1 hm, Nat.le_trans h.2.1 hm, Nat.le_trans h.2.2 hm⟩

def r15HeapEnvelope (source : Nat) (S T : r15HeapMachine) : Prop :=
  S.store.length ≤ T.store.length ∧ S.memo.length ≤ T.memo.length ∧
    ∃ es : r15HeapTrace, T.traceRev = es.reverse ++ S.traceRev ∧
      ∀ e ∈ es, r15HeapEventEnvelope source T.store.length T.memo.length e

theorem r15HeapEnvelope_refl (source : Nat) (S : r15HeapMachine) :
    r15HeapEnvelope source S S :=
  ⟨Nat.le_refl _, Nat.le_refl _, [], rfl, by simp⟩

theorem r15HeapEnvelope_source {s S : Nat} {A B : r15HeapMachine}
    (h : r15HeapEnvelope s A B) (hs : s ≤ S) : r15HeapEnvelope S A B := by
  obtain ⟨h0, h1, es, ht, he⟩ := h
  exact ⟨h0, h1, es, ht, fun e hm =>
    r15HeapEventEnvelope_mono (he e hm) hs (Nat.le_refl _) (Nat.le_refl _)⟩

theorem r15HeapEnvelope_trans {s : Nat} {S T U : r15HeapMachine}
    (h : r15HeapEnvelope s S T) (k : r15HeapEnvelope s T U) : r15HeapEnvelope s S U := by
  obtain ⟨h0, h1, xs, hx, he⟩ := h
  obtain ⟨k0, k1, ys, hy, ke⟩ := k
  refine ⟨Nat.le_trans h0 k0, Nat.le_trans h1 k1, xs ++ ys, ?_, ?_⟩
  · simpa only [List.reverse_append, List.append_assoc, hx] using hy
  · intro e hm
    rcases List.mem_append.1 hm with hm | hm
    · exact r15HeapEventEnvelope_mono (he e hm) (Nat.le_refl _) k0 k1
    · exact ke e hm

theorem r15HeapEnvelope_update (source : Nat) (S : r15HeapMachine) (H : r15HeapStore)
    (M : r15HeapMemo) (d : Nat) (e : r15HeapEvent)
    (h0 : S.store.length ≤ H.length) (h1 : S.memo.length ≤ M.length)
    (he : r15HeapEventEnvelope source H.length M.length e) :
    r15HeapEnvelope source S (r15HeapCharge {S with store := H, memo := M, dispatches := d} e) := by
  refine ⟨h0, h1, [e], rfl, ?_⟩
  intro f hf
  have ef : f = e := by simpa only [List.mem_singleton] using hf
  subst f
  exact he

theorem r15HeapPay_envelope {S T : r15HeapMachine} {e : r15HeapEvent} {u : Unit}
    (he : r15HeapEventEnvelope 0 S.store.length S.memo.length e)
    (h : r15HeapPay e S = some (u, T)) : r15HeapEnvelope 0 S T := by
  cases h
  exact r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) he

theorem r15HeapRead_envelope {S T : r15HeapMachine} {M : Memo} {a : Nat} {c : r15HeapCell}
    (hS : r15HeapModel S M) (ha : a < S.store.length)
    (h : r15HeapReadM a S = some (c, T)) : r15HeapEnvelope 0 S T := by
  unfold r15HeapReadM at h
  dsimp only at h
  split at h
  · cases h
  · rename_i d hd
    cases h
    have hw := r15HeapCell_words_bound (r15HeapExpand_lookup hS.1 hd).1
    have hs := r15HeapRead_steps S.store a
    apply r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.le_trans hs (r15HeapLimit_product (by omega) (by omega))
    · exact r15HeapLimit_linear (by simp)
    · apply r15HeapLimit_linear
      change a + r15HeapCell_words c + 2 ≤ 100 * (0 + S.store.length + S.memo.length + 1)
      omega

theorem r15HeapIntern_envelope {S T : r15HeapMachine} {M : Memo} {a : Nat} {c : r15HeapCell}
    (hS : r15HeapModel S M) (h : r15HeapInternM c S = some (a, T)) :
    r15HeapEnvelope 0 S T := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    obtain ⟨hc, casesQ⟩ := r15HeapIntern_cases hq
    have hw := r15HeapCell_words_bound hc
    have hs := r15HeapIntern_steps hS.1 hq
    rcases casesQ with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    all_goals
      apply r15HeapEnvelope_update _ _ _ _ _ _ (by simp) (Nat.le_refl _)
      refine ⟨?_, ?_, ?_⟩
      · apply r15HeapLimit_quadratic
        exact Nat.le_trans hs (Nat.mul_le_mul (by decide : 20 ≤ 100)
          (Nat.pow_le_pow_left (by simp only [List.length_cons, Nat.zero_add] <;> omega) 2))
      · apply r15HeapLimit_linear
        dsimp only
        simp only [Nat.zero_mul, Nat.one_mul, List.length_cons]
        omega
      · apply r15HeapLimit_linear
        dsimp only
        try simp only [List.length_cons]
        omega

theorem r15HeapMemo_envelope {S T : r15HeapMachine} {M : Memo}
    {k : r15HeapKey} {q : Option Nat} (hS : r15HeapModel S M)
    (ha : k.functionRoot < S.store.length) (hb : k.argumentRoot < S.store.length)
    (h : r15HeapMemoM k S = some (q, T)) : r15HeapEnvelope 0 S T := by
  cases h
  have hs := r15HeapMemoRead_steps S.store.length S.memo
    (r15HeapMemoExpand_bound hS.2.2.1) k ha hb
  have hkw : r15HeapKey_words k ≤ S.store.length + S.store.length + 3 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.le_of_lt ha) (Nat.le_of_lt hb)) 3
  apply r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨Nat.le_trans hs (r15HeapLimit_product (by omega) (by omega)),
    r15HeapLimit_linear (by simp), ?_⟩
  apply r15HeapLimit_linear
  change r15HeapKey_words k + 2 ≤ 100 * (0 + S.store.length + S.memo.length + 1)
  exact Nat.le_trans (Nat.add_le_add_right hkw 2) (by omega)

theorem r15HeapRecord_envelope {S T : r15HeapMachine} {k : r15HeapKey}
    {r d : Nat} {u : Unit} (ha : k.functionRoot < S.store.length)
    (hb : k.argumentRoot < S.store.length) (hr : r < S.store.length) (hd : d ≤ 1)
    (h : r15HeapRecordM k r d S = some (u, T)) : r15HeapEnvelope 0 S T := by
  cases h
  have hkw : r15HeapKey_words k ≤ S.store.length + S.store.length + 3 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.le_of_lt ha) (Nat.le_of_lt hb)) 3
  have hwords : r15HeapKey_words k + r + 2 ≤
      (S.store.length + S.store.length + 3) + S.store.length + 2 :=
    Nat.add_le_add_right (Nat.add_le_add hkw (Nat.le_of_lt hr)) 2
  apply r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · apply r15HeapLimit_linear
    change r15HeapKey_words k + r + 2 + d ≤
      100 * (0 + S.store.length + (S.memo.length + 1) + 1)
    exact Nat.le_trans (Nat.add_le_add hwords hd) (by omega)
  · apply r15HeapLimit_linear
    change r15HeapKey_words k + r + 2 ≤
      100 * (0 + S.store.length + (S.memo.length + 1) + 1)
    exact Nat.le_trans hwords (by omega)
  · apply r15HeapLimit_linear
    change r15HeapKey_words k + r + 2 + 2 ≤
      100 * (0 + S.store.length + (S.memo.length + 1) + 1)
    exact Nat.le_trans (Nat.add_le_add_right hwords 2) (by omega)

theorem r15HeapPush_envelope {S T : r15HeapMachine} {a b : Nat} {u : Unit}
    (ha : a < S.store.length) (hb : b < S.store.length)
    (h : r15HeapPushM a b S = some (u, T)) : r15HeapEnvelope 0 S T := by
  apply r15HeapPay_envelope (h := h)
  refine ⟨?_, ?_, ?_⟩ <;> apply r15HeapLimit_linear <;> dsimp only [r15HeapFrame_words] <;> omega

theorem r15HeapHold_envelope {S T : r15HeapMachine} {a : Nat} {u : Unit}
    (ha : a < S.store.length) (h : r15HeapHoldM a S = some (u, T)) : r15HeapEnvelope 0 S T := by
  apply r15HeapPay_envelope (h := h)
  refine ⟨?_, ?_, ?_⟩ <;> apply r15HeapLimit_linear <;> dsimp only <;> omega

theorem r15HeapDrop_envelope {S T : r15HeapMachine} {a : Nat} {u : Unit}
    (ha : a < S.store.length) (h : r15HeapDropM a S = some (u, T)) : r15HeapEnvelope 0 S T := by
  apply r15HeapPay_envelope (h := h)
  refine ⟨?_, ?_, ?_⟩ <;> apply r15HeapLimit_linear <;> dsimp only <;> omega

theorem r15HeapReturn_envelope {S T : r15HeapMachine} {a b r v : Nat}
    (ha : a < S.store.length) (hb : b < S.store.length) (hr : r < S.store.length)
    (h : r15HeapReturnM a b r S = some (v, T)) : r15HeapEnvelope 0 S T := by
  simp only [r15HeapReturnM, r15HeapBind_iff, r15HeapPure_iff] at h
  obtain ⟨u, U, hp, _, rfl⟩ := h
  apply r15HeapPay_envelope (h := hp)
  refine ⟨?_, ?_, ?_⟩ <;> apply r15HeapLimit_linear <;> dsimp only [r15HeapFrame_words] <;> omega

theorem r15HeapGo_model (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgo : r15HeapGoCorrect go) {p : Pos} {S T : r15HeapMachine} {M : Memo} {a b r : Nat}
    (hS : r15HeapModel S M) (ha : a < S.store.length) (hb : b < S.store.length)
    (h : go p a b S = some (r, T)) : ∃ N, r15HeapModel T N ∧ r < T.store.length := by
  obtain ⟨f, hf⟩ := r15HeapExpand_total S.store hS.1 a ha
  obtain ⟨z, hz⟩ := r15HeapExpand_total S.store hS.1 b hb
  obtain ⟨v, n, N, _, hm, hv, _, _⟩ := hgo p S T M a b r f z hS hf hz h
  exact ⟨N, hm, r15HeapExpand_address hv⟩

def r15HeapGoEnvelope (go : Pos → Nat → Nat → r15HeapM Nat) : Prop :=
  ∀ p S T M a b r, r15HeapModel S M → a < S.store.length → b < S.store.length →
    go p a b S = some (r, T) → r15HeapEnvelope 0 S T

theorem r15HeapIntern_result {S T : r15HeapMachine} {M : Memo} {a : Nat} {c : r15HeapCell}
    (hS : r15HeapModel S M) (h : r15HeapInternM c S = some (a, T)) :
    r15HeapModel T M ∧ a < T.store.length := by
  have hm := (r15HeapInternM_model hS h).1
  refine ⟨hm, ?_⟩
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    exact (r15HeapIntern_OK hS.1 hq).2

theorem r15HeapKRoot_envelope {S T : r15HeapMachine} {M : Memo} {a : Nat} {q : Option Nat}
    (hS : r15HeapModel S M) (ha : a < S.store.length)
    (h : r15HeapKRootM a S = some (q, T)) : r15HeapEnvelope 0 S T := by
  simp only [r15HeapKRootM, r15HeapBind_iff] at h
  obtain ⟨c, U, h1, h⟩ := h
  have hp := r15HeapRead_envelope hS ha h1
  obtain ⟨hc, hsu⟩ := r15HeapReadM_spec h1
  cases c with
  | leaf => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp
  | stem u => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp
  | fork u v =>
    have huv : u < S.store.length ∧ v < S.store.length := by
      simpa [r15HeapCell_valid] using (r15HeapExpand_lookup hS.1 hc).1
    simp only [r15HeapBind_iff] at h
    obtain ⟨d, V, h2, h⟩ := h
    have hp2 := r15HeapRead_envelope (r15HeapStable_model hsu hS)
      (by simpa only [hsu.1] using huv.1) h2
    have hp3 := r15HeapEnvelope_trans hp hp2
    cases d <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact hp3

theorem r15HeapConsult_envelope {S T : r15HeapMachine} {M : Memo} {a b : Nat}
    {ca cb : r15HeapCell} {q : r15HeapRequest} (hS : r15HeapModel S M)
    (ha : a < S.store.length) (hb : b < S.store.length)
    (h : r15HeapConsultM a b ca cb S = some (q, T)) : r15HeapEnvelope 0 S T := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨v, U, hm, h⟩ := h
  have hp := r15HeapMemo_envelope hS ha hb hm
  cases v <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact hp

theorem r15HeapPrepare_envelope {S T : r15HeapMachine} {M : Memo} {p : Pos}
    {a b : Nat} {q : r15HeapRequest} (hS : r15HeapModel S M)
    (ha : a < S.store.length) (hb : b < S.store.length)
    (h : r15HeapPrepareM p a b S = some (q, T)) : r15HeapEnvelope 0 S T := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨pu, S0, h0, ca, S1, h1, cb, S2, h2, lit, S3, h3, h⟩ := h
  have hs0 := r15HeapPush_spec h0
  have hs1 := r15HeapStable_trans hs0 (r15HeapReadM_spec h1).2
  have hs2 := r15HeapStable_trans hs1 (r15HeapReadM_spec h2).2
  have hs3 := r15HeapStable_trans hs2 (r15HeapKRootM_spec h3).2
  have hp0 := r15HeapPush_envelope ha hb h0
  have hp1 := r15HeapRead_envelope (r15HeapStable_model hs0 hS)
    (by simpa only [hs0.1] using ha) h1
  have hp2 := r15HeapRead_envelope (r15HeapStable_model hs1 hS)
    (by simpa only [hs1.1] using hb) h2
  have hp3 := r15HeapKRoot_envelope (r15HeapStable_model hs2 hS)
    (by simpa only [hs2.1] using ha) h3
  have hp := r15HeapEnvelope_trans (r15HeapEnvelope_trans (r15HeapEnvelope_trans hp0 hp1) hp2) hp3
  have finish (h : r15HeapConsultM a b ca cb S3 = some (q, T)) : r15HeapEnvelope 0 S T :=
    r15HeapEnvelope_trans hp (r15HeapConsult_envelope (r15HeapStable_model hs3 hS)
      (by simpa only [hs3.1] using ha) (by simpa only [hs3.1] using hb) h)
  cases p with
  | app => cases lit <;> exact finish h
  | branch =>
    cases lit with
    | none => exact finish h
    | some a => obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h; exact hp

theorem r15HeapSCombine_envelope (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgc : r15HeapGoCorrect go) (hge : r15HeapGoEnvelope go)
    {S T : r15HeapMachine} {M : Memo} {xz y b r : Nat}
    (hS : r15HeapModel S M) (hx : xz < S.store.length)
    (hy : y < S.store.length) (hb : b < S.store.length)
    (h : r15HeapSCombineM go xz y b S = some (r, T)) :
    r15HeapEnvelope 0 S T ∧ ∃ N, r15HeapModel T N ∧ r < T.store.length := by
  simp only [r15HeapSCombineM, r15HeapBind_iff] at h
  obtain ⟨q, U, hK, h⟩ := h
  have hp := r15HeapKRoot_envelope hS hx hK
  obtain ⟨hk, hsu⟩ := r15HeapKRootM_spec hK
  have hU := r15HeapStable_model hsu hS
  cases q with
  | some w =>
    obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    obtain ⟨v, _, hv⟩ := r15HeapKRoot_some_sound hS.1 hk
    exact ⟨hp, M, hU, by simpa only [hsu.1] using r15HeapExpand_address hv⟩
  | none =>
    simp only [r15HeapBind_iff, r15HeapPure_iff] at h
    obtain ⟨yz, A, h1, unit1, B, hhold, rr, C, h2, unit2, D, hdrop, rfl, rfl⟩ := h
    have hyU : y < U.store.length := by simpa only [hsu.1] using hy
    have hbU : b < U.store.length := by simpa only [hsu.1] using hb
    have h1P := hge .branch U A M y b yz hU hyU hbU h1
    obtain ⟨M1, hA, hyz⟩ := r15HeapGo_model go hgc hU hyU hbU h1
    have hh := r15HeapHold_envelope hyz hhold
    have hsB := r15HeapHold_spec hhold
    have hB := r15HeapStable_model hsB hA
    have hyzB : yz < B.store.length := by simpa only [hsB.1] using hyz
    have hxB : xz < B.store.length := by have h0 := hp.1; have h1 := h1P.1; have h2 := hh.1; omega
    have h2P := hge .app B C M1 xz yz rr hB hxB hyzB h2
    obtain ⟨M2, hC, hr⟩ := r15HeapGo_model go hgc hB hxB hyzB h2
    have hyzC : yz < C.store.length := Nat.lt_of_lt_of_le hyzB h2P.1
    have hd := r15HeapDrop_envelope hyzC hdrop
    have hsD := r15HeapDrop_spec hdrop
    exact ⟨r15HeapEnvelope_trans (r15HeapEnvelope_trans (r15HeapEnvelope_trans
      (r15HeapEnvelope_trans hp h1P) hh) h2P) hd,
      M2, r15HeapStable_model hsD hC, by simpa only [hsD.1] using hr⟩

theorem r15HeapBody_envelope (go : Pos → Nat → Nat → r15HeapM Nat)
    (hgc : r15HeapGoCorrect go) (hge : r15HeapGoEnvelope go)
    {S T : r15HeapMachine} {M : Memo} {ca cb : r15HeapCell} {b r d : Nat}
    (hS : r15HeapModel S M) (hca : r15HeapCell_valid S.store.length ca = true)
    (hcb : r15HeapCell_valid S.store.length cb = true) (hb : b < S.store.length)
    (h : r15HeapBodyM go ca cb b S = some ((r, d), T)) :
    r15HeapEnvelope 0 S T ∧ d ≤ 1 ∧ ∃ N, r15HeapModel T N ∧ r < T.store.length := by
  cases ca with
  | leaf =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hm, hr⟩ := r15HeapIntern_result hS hi
    exact ⟨r15HeapIntern_envelope hS hi, by omega, M, hm, hr⟩
  | stem u =>
    simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
    obtain ⟨r0, T0, hi, ⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hm, hr⟩ := r15HeapIntern_result hS hi
    exact ⟨r15HeapIntern_envelope hS hi, by omega, M, hm, hr⟩
  | fork u v =>
    have huv : u < S.store.length ∧ v < S.store.length := by simpa [r15HeapCell_valid] using hca
    simp only [r15HeapBodyM, r15HeapBind_iff] at h
    obtain ⟨cu, U, hread, h⟩ := h
    have hp := r15HeapRead_envelope hS huv.1 hread
    obtain ⟨hcu, hsu⟩ := r15HeapReadM_spec hread
    have hU := r15HeapStable_model hsu hS
    have hc := (r15HeapExpand_lookup hS.1 hcu).1
    cases cu with
    | leaf =>
      have he := (r15HeapPure_iff _ _ _ _).1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact ⟨hp, by omega, M, hU, by simpa only [hsu.1] using huv.2⟩
    | stem x =>
      have hx : x < U.store.length := by simpa [r15HeapCell_valid, hsu.1] using hc
      have hbU : b < U.store.length := by simpa only [hsu.1] using hb
      simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
      obtain ⟨xz, A, h1, unit1, B, hhold, rr, C, hcombine,
        unit2, D, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
      have h1P := hge .branch U A M x b xz hU hx hbU h1
      obtain ⟨M1, hA, hxz⟩ := r15HeapGo_model go hgc hU hx hbU h1
      have hh := r15HeapHold_envelope hxz hhold
      have hsB := r15HeapHold_spec hhold
      have hB := r15HeapStable_model hsB hA
      have hxzB : xz < B.store.length := by simpa only [hsB.1] using hxz
      have hvB : v < B.store.length :=
        Nat.lt_of_lt_of_le huv.2 (Nat.le_trans hp.1 (Nat.le_trans h1P.1 hh.1))
      have hbB : b < B.store.length := by have h0 := hp.1; have h1 := h1P.1; have h2 := hh.1; omega
      obtain ⟨hcombineP, M2, hC, hr⟩ := r15HeapSCombine_envelope go hgc hge hB hxzB hvB hbB hcombine
      have hxzC : xz < C.store.length := Nat.lt_of_lt_of_le hxzB hcombineP.1
      have hd := r15HeapDrop_envelope hxzC hdrop
      have hsD := r15HeapDrop_spec hdrop
      exact ⟨r15HeapEnvelope_trans (r15HeapEnvelope_trans (r15HeapEnvelope_trans
        (r15HeapEnvelope_trans hp h1P) hh) hcombineP) hd, by omega,
        M2, r15HeapStable_model hsD hC, by simpa only [hsD.1] using hr⟩
    | fork w x =>
      have hwx : w < S.store.length ∧ x < S.store.length := by simpa [r15HeapCell_valid] using hc
      cases cb with
      | leaf =>
        have he := (r15HeapPure_iff _ _ _ _).1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨hp, by omega, M, hU, by simpa only [hsu.1] using hwx.1⟩
      | stem z =>
        have hxU : x < U.store.length := by simpa only [hsu.1] using hwx.2
        have hzU : z < U.store.length := by simpa [r15HeapCell_valid, hsu.1] using hcb
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨rr, A, h1, ⟨rfl, rfl⟩, rfl⟩ := h
        have h1P := hge .app U A M x z rr hU hxU hzU h1
        obtain ⟨N, hm, hr⟩ := r15HeapGo_model go hgc hU hxU hzU h1
        exact ⟨r15HeapEnvelope_trans hp h1P, by omega, N, hm, hr⟩
      | fork z t =>
        have hzt : z < S.store.length ∧ t < S.store.length := by simpa [r15HeapCell_valid] using hcb
        have hvU : v < U.store.length := by simpa only [hsu.1] using huv.2
        have hzU : z < U.store.length := by simpa only [hsu.1] using hzt.1
        simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
        obtain ⟨yz, A1, h1, unit1, B1, hhold, rr, A2, h2,
          unit2, B2, hdrop, ⟨rfl, rfl⟩, rfl⟩ := h
        have h1P := hge .app U A1 M v z yz hU hvU hzU h1
        obtain ⟨M1, hA1, hyz⟩ := r15HeapGo_model go hgc hU hvU hzU h1
        have hh := r15HeapHold_envelope hyz hhold
        have hsB := r15HeapHold_spec hhold
        have hB1 := r15HeapStable_model hsB hA1
        have hyzB : yz < B1.store.length := by simpa only [hsB.1] using hyz
        have htB : t < B1.store.length :=
          Nat.lt_of_lt_of_le hzt.2 (Nat.le_trans hp.1 (Nat.le_trans h1P.1 hh.1))
        have h2P := hge .app B1 A2 M1 yz t rr hB1 hyzB htB h2
        obtain ⟨M2, hA2, hr⟩ := r15HeapGo_model go hgc hB1 hyzB htB h2
        have hyzA : yz < A2.store.length := Nat.lt_of_lt_of_le hyzB h2P.1
        have hd := r15HeapDrop_envelope hyzA hdrop
        have hsD := r15HeapDrop_spec hdrop
        exact ⟨r15HeapEnvelope_trans (r15HeapEnvelope_trans (r15HeapEnvelope_trans
          (r15HeapEnvelope_trans hp h1P) hh) h2P) hd, by omega,
          M2, r15HeapStable_model hsD hA2, by simpa only [hsD.1] using hr⟩

theorem r15HeapEval_envelope (fuel : Nat) : r15HeapGoEnvelope (r15HeapEval fuel) := by
  induction fuel with
  | zero => intro p S T M a b r hS ha hb h; cases h
  | succ fuel ih =>
    intro p S T M a b r hS ha hb h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨q, U, hprep, h⟩ := h
    have hp := r15HeapPrepare_envelope hS ha hb hprep
    obtain ⟨f, hf⟩ := r15HeapExpand_total S.store hS.1 a ha
    obtain ⟨z, hz⟩ := r15HeapExpand_total S.store hS.1 b hb
    obtain ⟨hsu, hq⟩ := r15HeapPrepare_spec hS hf hz hprep
    have hU := r15HeapStable_model hsu hS
    have haU : a < U.store.length := by simpa only [hsu.1] using ha
    have hbU : b < U.store.length := by simpa only [hsu.1] using hb
    cases q with
    | answer rr =>
      obtain ⟨v, hv, _⟩ := hq
      have hrU : rr < U.store.length := by simpa only [hsu.1] using r15HeapExpand_address hv
      exact r15HeapEnvelope_trans hp (r15HeapReturn_envelope haU hbU hrU h)
    | dispatch ca cb =>
      obtain ⟨hca, hcb, _, _⟩ := hq
      have hcaU : r15HeapCell_valid U.store.length ca = true := by
        simpa only [hsu.1] using (r15HeapExpand_lookup hS.1 hca).1
      have hcbU : r15HeapCell_valid U.store.length cb = true := by
        simpa only [hsu.1] using (r15HeapExpand_lookup hS.1 hcb).1
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, d⟩, V, hbody, unit, W, hrecord, hreturn⟩ := h
      obtain ⟨hbP, hd, N, hV, hrV⟩ := r15HeapBody_envelope (r15HeapEval fuel)
        (r15HeapEval_correct fuel) ih hU hcaU hcbU hbU hbody
      have haV := Nat.lt_of_lt_of_le haU hbP.1
      have hbV := Nat.lt_of_lt_of_le hbU hbP.1
      have hrec := r15HeapRecord_envelope haV hbV hrV hd hrecord
      have hWstore : W.store = V.store := by cases hrecord; rfl
      have hret := r15HeapReturn_envelope
        (by simpa only [hWstore] using haV) (by simpa only [hWstore] using hbV)
        (by simpa only [hWstore] using hrV) hreturn
      exact r15HeapEnvelope_trans (r15HeapEnvelope_trans (r15HeapEnvelope_trans hp hbP) hrec) hret

theorem r15HeapEncode_result (t : Tree) {S T : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncode t S = some (a, T)) :
    r15HeapModel T M ∧ a < T.store.length := by
  induction t generalizing S T a with
  | leaf => exact r15HeapIntern_result hS h
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨u, U, h1, h2⟩ := h
    exact r15HeapIntern_result (ih hS h1).1 h2
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨x, U, h1, y, V, h2, h3⟩ := h
    exact r15HeapIntern_result (ihu (iht hS h1).1 h2).1 h3

theorem r15HeapEncode_envelope (t : Tree) {S T : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncode t S = some (a, T)) :
    r15HeapEnvelope t.size S T := by
  induction t generalizing S T a with
  | leaf => exact r15HeapEnvelope_source (r15HeapIntern_envelope hS h) (by omega)
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨u, U, h1, h2⟩ := h
    have hm := (r15HeapEncode_result t hS h1).1
    exact r15HeapEnvelope_trans
      (r15HeapEnvelope_source (ih hS h1) (by simp [Tree.size]))
      (r15HeapEnvelope_source (r15HeapIntern_envelope hm h2) (by omega))
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨x, U, h1, y, V, h2, h3⟩ := h
    have hm1 := (r15HeapEncode_result t hS h1).1
    have hm2 := (r15HeapEncode_result u hm1 h2).1
    exact r15HeapEnvelope_trans
      (r15HeapEnvelope_trans
        (r15HeapEnvelope_source (iht hS h1) (by simp only [Tree.size]; omega))
        (r15HeapEnvelope_source (ihu hm1 h2) (by simp only [Tree.size]; omega)))
      (r15HeapEnvelope_source (r15HeapIntern_envelope hm2 h3) (by omega))

def r15HeapEncodeArena (source initial : Nat) : Nat := (initial + source + 1 + 3) * source

theorem r15HeapArena_bound (s n q l : Nat) (hn : n ≤ q) :
    r15HeapEncodeArena s n ≤ 4 * (s + q + l + 1) ^ 2 := by
  calc
    _ ≤ (4 * (s + q + l + 1)) * (s + q + l + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (s + q + l + 1) ^ 2 := by simp [Nat.pow_succ, Nat.mul_assoc]

theorem r15HeapEncodeEntry_envelope (s n l : Nat) :
    r15HeapEventEnvelope s n l
      { steps := s + r15HeapEncodeArena s n + 1,
        allocated := r15HeapEncodeArena s n, retained := r15HeapEncodeArena s n,
        workspace := s + 1 } := by
  have ha := r15HeapArena_bound s n n l (Nat.le_refl _)
  have hk : s + n + l + 1 ≤ (s + n + l + 1) ^ 2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (by omega : 0 < s + n + l + 1) (by decide : 1 ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · apply r15HeapLimit_quadratic; dsimp only; omega
  · apply r15HeapLimit_quadratic; dsimp only; omega
  · apply r15HeapLimit_linear; dsimp only; omega

theorem r15HeapEncodeExit_envelope (s n q l a : Nat) (hn : n ≤ q) (ha : a < q) :
    r15HeapEventEnvelope s q l
      { steps := r15HeapEncodeArena s n + a + 2,
        released := r15HeapEncodeArena s n, workspace := a + 1 } := by
  have hA := r15HeapArena_bound s n q l hn
  have hk : s + q + l + 1 ≤ (s + q + l + 1) ^ 2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (by omega : 0 < s + q + l + 1) (by decide : 1 ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · apply r15HeapLimit_quadratic; dsimp only; omega
  · apply r15HeapLimit_linear; simp
  · apply r15HeapLimit_linear; dsimp only; omega

theorem r15HeapEncodePaid_envelope (t : Tree) {S T : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncodePaid t S = some (a, T)) :
    r15HeapEnvelope t.size S T := by
  let arena := r15HeapEncodeArena t.size S.store.length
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
    have hp : r15HeapEnvelope t.size S P :=
      r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
        (r15HeapEncodeEntry_envelope _ _ _)
    have hP : r15HeapModel P M := r15HeapModel_charge hS
      { steps := t.size + arena + 1, allocated := arena, retained := arena, workspace := t.size + 1 }
    have hi := r15HeapEncode_envelope t hP he
    have hx := (r15HeapEncode_result t hP he).2
    have hsu : S.store.length ≤ U.store.length := Nat.le_trans hp.1 hi.1
    have ht : r15HeapEnvelope t.size U
        (r15HeapCharge U
          { steps := arena + a + 2, released := arena, workspace := a + 1 }) :=
      r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
        (r15HeapEncodeExit_envelope _ _ _ _ _ hsu hx)
    exact r15HeapEnvelope_trans (r15HeapEnvelope_trans hp hi) ht

theorem r15HeapDeliveryEvent_envelope {S : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (ha : a < S.store.length) :
    r15HeapEventEnvelope 0 S.store.length S.memo.length
      { steps := ((r15HeapWireGraph S.store a).length + 1) ^ 2 + S.store.length + a + 1,
        allocated := (r15HeapWireGraph S.store a).length,
        retained := (r15HeapWireGraph S.store a).length,
        workspace := 2 * (r15HeapWireGraph S.store a).length + S.store.length + a + 2 } := by
  let K := 0 + S.store.length + S.memo.length + 1
  have hk : 0 < K := by dsimp [K]; omega
  have h12 : K ≤ K ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
  have h24 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hk (by decide : 2 ≤ 4)
  have hG : (r15HeapWireGraph S.store a).length ≤ 5 * K ^ 2 :=
    Nat.le_trans (r15HeapGraph_length_bound S.store hS.1 a ha)
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by dsimp [K]; omega) 2))
  have hp : ((r15HeapWireGraph S.store a).length + 1) ^ 2 ≤ 36 * K ^ 4 := by
    calc
      _ ≤ (6 * K ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 36 * K ^ 4 := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hq : S.store.length ≤ K := by dsimp [K]; omega
  have haK : a + 1 ≤ K := Nat.le_trans (Nat.succ_le_of_lt ha) hq
  have hq2 : S.store.length ≤ K ^ 2 := Nat.le_trans hq h12
  have ha2 : a + 1 ≤ K ^ 2 := Nat.le_trans haK h12
  have hq4 : S.store.length ≤ K ^ 4 := Nat.le_trans hq2 h24
  have ha4 : a + 1 ≤ K ^ 4 := Nat.le_trans ha2 h24
  refine ⟨?_, ?_, ?_⟩
  · change ((r15HeapWireGraph S.store a).length + 1) ^ 2 + S.store.length + a + 1 ≤
      100 * K ^ 4
    omega
  · apply r15HeapLimit_quadratic
    change (r15HeapWireGraph S.store a).length ≤ 100 * K ^ 2
    omega
  · apply r15HeapLimit_quadratic
    change 2 * (r15HeapWireGraph S.store a).length + S.store.length + a + 2 ≤
      100 * K ^ 2
    omega

theorem r15HeapDeliverGraph_envelope {S T : r15HeapMachine} {M : Memo} {a : Nat}
    {out : List r15HeapWire} (hS : r15HeapModel S M) (ha : a < S.store.length)
    (h : r15HeapDeliverGraphM a S = some (out, T)) : r15HeapEnvelope 0 S T := by
  unfold r15HeapDeliverGraphM at h
  rw [ite_eq_left ha] at h
  cases h
  exact r15HeapEnvelope_update _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)
    (r15HeapDeliveryEvent_envelope hS ha)

end Tree
end TreeCalculus
