import TreeCalculus.ReflHeapPushForeignBits

namespace TreeCalculus.Tree
set_option maxHeartbeats 3000000

def rhpPending : rhpParseResume → Nat
  | .capacity | .root _ => 0
  | .stem _ _ _ a | .forkLeft _ _ _ a | .forkRight _ _ _ a _ => a.length

/-- Every pending reversal cell was prepaid by consuming bits. -/
def rhpBitRank : rhpBitStoreCfg → Nat
  | .start bs => bs.length + 3
  | .unary bs _ k => bs.length + rhpPending k + 2
  | .cells _ _ _ bs acc => bs.length + acc.length + 2
  | .reverse a _ _ _ => a.length + 1
  | .done _ _ _ | .failed => 0

theorem rhpBitRank_step {c d : rhpBitStoreCfg} {a : Fin 9}
    (h : rhpBitStoreNext c = some (a,d)) : rhpBitRank d < rhpBitRank c := by
  unfold rhpBitStoreNext at h
  split at h <;> try contradiction
  all_goals
    try
      have finish (k : rhpParseResume) (u : rhpUnary) (bs : List Bool)
          (he : some (rhpBitStoreAfter k u bs) = some (a,d)) :
          rhpBitRank d < bs.length + 3 + rhpPending k + 2 := by
        cases k <;> cases he <;> simp [rhpBitRank, rhpPending] <;> omega
      exact finish _ _ _ h
  all_goals cases h <;> simp [rhpBitRank, rhpPending] <;> omega

private theorem bitEnd {c : rhpBitStoreCfg} (h : rhpBitStoreNext c = none) :
    c = .failed ∨ ∃ H a r, c = .done H a r := by
  unfold rhpBitStoreNext at h
  split at h <;> try contradiction
  · exact Or.inr ⟨_,_,_,rfl⟩
  · exact Or.inl rfl

theorem rhpBitBound (fuel : Nat) (c : rhpBitStoreCfg) (h : rhpBitRank c ≤ fuel) :
    ∃ d t a, rhpStoreIOExec (.parse c) t a (.parse d) ∧ t ≤ fuel ∧ a ≤ 8*t ∧
      rhpStoreIORunFor fuel (.parse c) = (a,.parse d) ∧ rhpBitStoreNext d = none := by
  induction fuel generalizing c with
  | zero =>
    refine ⟨c,0,0,.refl _,by simp,by simp,rfl,?_⟩
    cases he : rhpBitStoreNext c with
    | none => rfl
    | some x => obtain ⟨a,d⟩ := x; have := rhpBitRank_step he; omega
  | succ n ih =>
    cases he : rhpBitStoreNext c with
    | none =>
      exact ⟨c,0,0,.refl _,by simp,by simp,by simp [rhpStoreIORunFor,rhpStoreIONext,he],he⟩
    | some x =>
      obtain ⟨k,e⟩ := x
      have := rhpBitRank_step he
      obtain ⟨d,t,a,run,ht,ha,hr,hd⟩ := ih e (by omega)
      have hs : rhpStoreIOStep (.parse c) k.val (.parse e) := by
        simp [rhpStoreIOStep,rhpStoreIONext,he]
      refine ⟨d,_,_,.cons hs run,by omega,by omega,?_,hd⟩
      unfold rhpStoreIOStep at hs
      simp only [rhpStoreIORunFor,hs,hr]

private theorem bitPad {c d : rhpStoreIOCfg} {t a : Nat}
    (p : rhpStoreIOExec c t a d) (hd : rhpStoreIONext d = none) (n : Nat) (h : t ≤ n) :
    rhpStoreIORunFor n c = (a,d) := by
  induction p generalizing n with
  | refl => cases n <;> simp [rhpStoreIORunFor,hd]
  | cons hs _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold rhpStoreIOStep at hs
      simp only [rhpStoreIORunFor,hs,ih hd n (by omega)]

/-- A single executable fuel limit decides the exact image of the wire
encoder. Canonicality alone does not guarantee valid pointers. -/
theorem rhpBitBound_failed_iff (bs : List Bool) :
    (rhpStoreIORunFor (bs.length+3) (.parse (.start bs))).2 = .parse .failed ↔
      ¬ ∃ G n, bs = rhpOutputBits (r15HeapWireGraph G n) := by
  obtain ⟨d,t,a,run,_,_,hr,hd⟩ := rhpBitBound (bs.length+3) (.start bs) (Nat.le_refl _)
  rw [hr]
  constructor
  · intro he
    cases rhpStoreIOCfg.parse.inj he
    rintro ⟨G,n,rfl⟩
    obtain ⟨s,b,hg,_⟩ := rhpParse_graph_runs G n
    have e := (bitPad run rfl (t+s) (by omega)).symm.trans
      (bitPad (rhpStoreIOExec_parse hg) rfl (t+s) (by omega))
    cases e
  · intro hn
    rcases bitEnd hd with rfl | ⟨H,c,r,rfl⟩
    · rfl
    obtain ⟨G,n,he,_⟩ := rhpBitStore_success_inverse run
    exact (hn ⟨G,n,he⟩).elim

def rhpAddressCheck : r15HeapStore → Bool
  | [] => true
  | c :: H => rhpAddressCheck H && r15HeapCell_valid H.length c

theorem rhpAddressCheck_iff (H : r15HeapStore) : rhpAddressCheck H = true ↔ r15HeapOK H := by
  induction H <;> simp_all [rhpAddressCheck, r15HeapOK]

/-- The validation pass rejects invalid unreachable cells as well.
Only the bit reader is charged in the transition ledger. -/
def rhpCheckedBits (bs : List Bool) : Option r15HeapRoot :=
  match (rhpStoreIORunFor (bs.length+3) (.parse (.start bs))).2 with
  | .parse (.done H _ r) =>
    let G := H.map rhpCellVal
    if rhpAddressCheck G = true ∧ r.length < G.length then some (G,r.length) else none
  | _ => none

theorem rhpCheckedBits_iff (bs : List Bool) (G : r15HeapStore) (n : Nat) :
    rhpCheckedBits bs = some (G,n) ↔
      bs = rhpOutputBits (r15HeapWireGraph G n) ∧ r15HeapOK G ∧ n < G.length := by
  have clean (H : r15HeapStore) : (rhpStoreOf H).map rhpCellVal = H := by
    induction H <;> simp_all [rhpStoreOf]
  obtain ⟨d,t,a,run,_,_,hr,hd⟩ := rhpBitBound (bs.length+3) (.start bs) (Nat.le_refl _)
  unfold rhpCheckedBits
  rw [hr]
  constructor
  · rcases bitEnd hd with rfl | ⟨H,c,r,rfl⟩
    · simp
    obtain ⟨G',n',he,rfl,rfl,rfl⟩ := rhpBitStore_success_inverse run
    simp only [clean,rhpUnaryOf_length,rhpAddressCheck_iff]
    split
    · rename_i h
      intro eq
      cases eq
      exact ⟨he,by simpa only [clean,rhpUnaryOf_length,rhpAddressCheck_iff] using h⟩
    · simp
  · rintro ⟨rfl,hG,hn⟩
    obtain ⟨s,b,hg,_⟩ := rhpParse_graph_runs G n
    have ht : rhpStoreIONext (.parse d) = none := by simp [rhpStoreIONext,hd]
    have e := (bitPad run ht (t+s) (by omega)).symm.trans
      (bitPad (rhpStoreIOExec_parse hg) rfl (t+s) (by omega))
    have de := rhpStoreIOCfg.parse.inj (Prod.mk.inj e).2
    rw [de]
    simp [rhpBitStoreOf,clean,rhpAddressCheck_iff,hG,hn]

theorem rhpCheckedBits_expands {bs : List Bool} {G : r15HeapStore} {n : Nat}
    (h : rhpCheckedBits bs = some (G,n)) : ∃ v, r15HeapExpand G n = some v := by
  obtain ⟨_,hG,hn⟩ := (rhpCheckedBits_iff bs G n).mp h
  exact r15HeapExpand_total G hG n hn

end TreeCalculus.Tree
