/-
External bit streams. Both results concern the existing transitions, with
no trust in the writer. Decoding a descriptor does not validate pointers.
-/
import TreeCalculus.ReflHeapPushStoreRoundtrip
import TreeCalculus.ReflHeapPushParseReject

namespace TreeCalculus.Tree
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem rhpStore_unique {c d e : rhpStoreIOCfg} {t a u b : Nat}
    (p : rhpStoreIOExec c t a d) (hd : rhpStoreIONext d = none)
    (q : rhpStoreIOExec c u b e) (he : rhpStoreIONext e = none) : d = e := by
  induction p generalizing u b with
  | refl =>
    cases q with
    | refl => rfl
    | cons hs _ => simp [rhpStoreIOStep, hd] at hs
  | cons hs _ ih =>
    cases q with
    | refl => simp [rhpStoreIOStep, he] at hs
    | cons hq rest =>
      unfold rhpStoreIOStep at hs hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hq))
      exact ih hd rest

private def rhpCoded (bs : List Bool) := ∃ xs, bs = rhpOutputBits xs
private def rhpSuffix : rhpBitStoreCfg → Prop
  | .start bs | .unary bs _ _ | .cells _ _ _ bs _ => rhpCoded bs
  | .failed => False
  | _ => True

private theorem rhpBackCode {c d : rhpBitStoreCfg} {a : Fin 9}
    (h : rhpBitStoreNext c = some (a, d)) (hd : rhpSuffix d) : rhpSuffix c := by
  unfold rhpBitStoreNext at h
  split at h <;> try contradiction
  all_goals
    try
      have bridge {k : rhpParseResume} {u : rhpUnary} {bs : List Bool}
          (he : some (rhpBitStoreAfter k u bs) = some (a, d)) : rhpCoded bs := by
        cases k <;> cases he <;> exact hd
      have good := bridge h
      obtain ⟨xs, rfl⟩ := good
      exact ⟨.zero :: xs, rfl⟩
  all_goals cases h
  all_goals
    simp only [rhpSuffix, rhpCoded] at hd ⊢
    try first
      | exact hd
      | contradiction
      | trivial
      | exact ⟨[], rfl⟩
  all_goals
    obtain ⟨xs, eq⟩ := hd
    rw [eq]
    first
      | exact ⟨.one :: xs, rfl⟩
      | exact ⟨.zero :: xs, rfl⟩
      | exact ⟨.leafTag :: xs, rfl⟩
      | exact ⟨.stemTag :: xs, rfl⟩
      | exact ⟨.forkTag :: xs, rfl⟩

private def rhpStoreSuffix : rhpStoreIOCfg → Prop
  | .parse c => rhpSuffix c
  | .io _ => True

private theorem rhpBackRun {c d : rhpStoreIOCfg} {t a : Nat}
    (p : rhpStoreIOExec c t a d) (hd : rhpStoreSuffix d) : rhpStoreSuffix c := by
  induction p with
  | refl => exact hd
  | @cons c d _ _ _ _ h _ ih =>
    have h' := ih hd
    cases c with
    | io => exact True.intro
    | parse c =>
      simp only [rhpStoreIOStep, rhpStoreIONext] at h
      obtain ⟨⟨_, _⟩, he, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact rhpBackCode he h'

/-- Any successful run on foreign bits fixes the whole stream, the ordered
store, the capacity and the root. No suffix can be ignored. -/
theorem rhpBitStore_success_inverse {bs : List Bool} {H : rhpStore} {cap r : rhpUnary}
    {t a : Nat} (p : rhpStoreIOExec (.parse (.start bs)) t a (.parse (.done H cap r))) :
    ∃ G n, bs = rhpOutputBits (r15HeapWireGraph G n) ∧
      H = rhpStoreOf G ∧ cap = rhpUnaryOf G.length ∧ r = rhpUnaryOf n := by
  obtain ⟨xs, rfl⟩ : rhpCoded bs := rhpBackRun p True.intro
  obtain ⟨_, _, _, q, _⟩ := rhpParse_exact_resources xs
  have h := rhpStoreIOExec_parse q
  unfold rhpParseExpected at h
  cases he : r15HeapReadWireGraph xs with
  | none =>
    rw [he] at h
    cases rhpStore_unique p rfl h rfl
  | some v =>
    obtain ⟨G, n⟩ := v
    rw [he] at h
    have e := rhpStore_unique p rfl h rfl
    simp only [rhpBitStoreOf, rhpStoreIOCfg.parse.injEq, rhpBitStoreCfg.done.injEq] at e
    exact ⟨G, n, congrArg rhpOutputBits (rhpReadWireGraph_inverse he), e⟩

private def rhpBadFrom (input rest : List Bool) (acc : List r15HeapWire) :=
  ∃ t a, rhpIOExec (.read input rest acc) t a .bad

private theorem rhpRead_cases (input : List Bool) :
    ∀ (rest : List Bool) (acc : List r15HeapWire), rhpCoded rest ∨ rhpBadFrom input rest acc
  | [], _ => .inl ⟨[], rfl⟩
  | [_], _ => .inr ⟨_, _, rhpIOExec_one (a := 8) rfl⟩
  | [_, _], _ => .inr ⟨_, _, rhpIOExec_one (a := 8) rfl⟩
  | a :: b :: c :: rest, acc => by
    cases h : rhpReadCode a b c with
    | none =>
      exact .inr ⟨_, _, rhpIOExec_one (a := 8) (by simp [rhpIOStep, rhpIONext, h])⟩
    | some x =>
      rcases rhpRead_cases input rest (x :: acc) with ⟨xs, rfl⟩ | ⟨_, _, p⟩
      · left
        refine ⟨x :: xs, ?_⟩
        cases a <;> cases b <;> cases c <;> cases h <;> rfl
      · right
        exact ⟨_, _, rhpIOExec.cons (a := 2) (by simp [rhpIOStep, rhpIONext, h]) p⟩

/-- The bad branch detects exactly truncation or an unused triple. This
first reader checks token coding only. The store reader checks the grammar. -/
theorem rhpIO_bad_iff (bs : List Bool) :
    (∃ t a, rhpIOExec (.read bs bs []) t a .bad) ↔ ¬ ∃ xs, bs = rhpOutputBits xs := by
  constructor
  · rintro ⟨_, _, p⟩ ⟨xs, rfl⟩
    let input := rhpOutputBits xs
    have q := rhpIOExec_read input xs []
    have w := rhpIOExec_reverse (.words input) (fun _ _ _ => rfl) xs.reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at q w
    have s : rhpIOStep (.read input [] xs.reverse) 8 (.words input xs.reverse []) := rfl
    have e : rhpIOStep (.words input [] xs) 8 (.done input xs) := rfl
    have good := rhpIOExec_trans q (.cons s (rhpIOExec_trans w (rhpIOExec_one e)))
    have bad := rhpStoreIOExec_io p
    have g := rhpStoreIOExec_io good
    have t : rhpStoreIOStep (.io (.done input xs)) 8 (.parse (.start input)) := rfl
    obtain ⟨_, _, _, r, _⟩ := rhpParse_exact_resources xs
    have r' := rhpStoreIOExec_parse r
    have stop : rhpStoreIONext (.parse (rhpBitStoreOf (rhpParseExpected xs))) = none := by
      unfold rhpParseExpected
      split <;> rfl
    cases rhpStore_unique bad rfl (rhpStoreIOExec_trans g (.cons t r')) stop
  · intro hn
    exact (rhpRead_cases bs bs []).resolve_left hn

end TreeCalculus.Tree
