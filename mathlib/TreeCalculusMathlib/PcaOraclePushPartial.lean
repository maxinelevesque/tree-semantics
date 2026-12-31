/-
# Blocking queries to a partial Nat-valued oracle

The oracle instruction has exactly the partial value O(n). A query with no
answer blocks its caller; it does not return zero, false, an error value, or
a decidable timeout. Successful execution traces record (argument, answer)
pairs, in call order. Their ordinary-work convention is the frozen popExec
convention. Only completed answers occur in a successful finite ledger.

`popPartialBool_eval` specializes the new semantics to the ACTUAL pco14
Boolean evaluator on all raw indices. The two counted Boolean bridges
preserve ordinary work and query arguments. General erasure and finite-run
lifting retain the defined nonzero prefix of minimization. Oracle information
extension preserves the same answered trace and work.

Not proved here. No algorithm decides absence or executes an arbitrary
mathematical partial oracle. No cost is assigned to completing a blocked
query, no partial-oracle PCA/universal index is constructed, and no
classification or geometric-morphism assertion follows.
-/
import TreeCalculusMathlib.PcaOraclePushRun

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

noncomputable def popPartialEval (O : Nat →. Nat) : popCode → Nat →. Nat
  | .zero => fun _ => Part.some 0
  | .succ => fun n => Part.some (n + 1)
  | .left => fun n => Part.some n.unpair.1
  | .right => fun n => Part.some n.unpair.2
  | .oracle => O
  | .pair f g => fun n => Nat.pair <$> popPartialEval O f n <*> popPartialEval O g n
  | .comp f g => fun n => popPartialEval O g n >>= popPartialEval O f
  | .prec f g => Nat.unpaired fun a m =>
      m.rec (popPartialEval O f a) fun k ih =>
        ih >>= fun r => popPartialEval O g (Nat.pair a (Nat.pair k r))
  | .rfind f => Nat.unpaired fun a m =>
      (Nat.rfind fun k => (fun v => v = 0) <$>
        popPartialEval O f (Nat.pair a (k + m))).map (fun k => k + m)

noncomputable def popPartialRawEval (O : Nat →. Nat) (e n : Nat) : Part Nat :=
  popPartialEval O (popDecode e) n

theorem popPartialEval_pair (O : Nat →. Nat) (f g : popCode) (n : Nat) :
    popPartialEval O (.pair f g) n =
      Nat.pair <$> popPartialEval O f n <*> popPartialEval O g n := rfl

theorem popPartialEval_comp (O : Nat →. Nat) (f g : popCode) (n : Nat) :
    popPartialEval O (.comp f g) n = popPartialEval O g n >>= popPartialEval O f := rfl

theorem popPartialEval_prec (O : Nat →. Nat) (f g : popCode) (n : Nat) :
    popPartialEval O (.prec f g) n = n.unpaired fun a m =>
      m.rec (popPartialEval O f a) fun k ih =>
        ih >>= fun r => popPartialEval O g (Nat.pair a (Nat.pair k r)) := rfl

theorem popPartialEval_comp_mem (O : Nat →. Nat) (f g : popCode) (n r : Nat) :
    r ∈ popPartialEval O (.comp f g) n ↔
      ∃ x, x ∈ popPartialEval O g n ∧ r ∈ popPartialEval O f x := by
  rw [popPartialEval_comp]
  change r ∈ Part.bind (popPartialEval O g n) (fun x => popPartialEval O f x) ↔ _
  exact Part.mem_bind_iff

@[simp] theorem popPartialEval_prec_zero (O : Nat →. Nat) (f g : popCode) (a : Nat) :
    popPartialEval O (.prec f g) (Nat.pair a 0) = popPartialEval O f a := by
  rw [popPartialEval_prec, Nat.unpaired, Nat.unpair_pair]
  rfl

theorem popPartialEval_prec_succ (O : Nat →. Nat) (f g : popCode) (a k : Nat) :
    popPartialEval O (.prec f g) (Nat.pair a (k + 1)) =
      popPartialEval O (.prec f g) (Nat.pair a k) >>=
        fun x => popPartialEval O g (Nat.pair a (Nat.pair k x)) := by
  rw [popPartialEval_prec, popPartialEval_prec, Nat.unpaired, Nat.unpaired,
    Nat.unpair_pair, Nat.unpair_pair]

theorem popPartialEval_rfind (O : Nat →. Nat) (f : popCode) (n : Nat) :
    popPartialEval O (.rfind f) n =
      (Nat.rfind fun k => (fun v => v = 0) <$>
        popPartialEval O f (Nat.pair n.unpair.1 (k + n.unpair.2))).map
          (fun k => k + n.unpair.2) := rfl

theorem popPartialSearch_zero (O : Nat →. Nat) (f : popCode) (a m : Nat)
    (hz : 0 ∈ popPartialEval O f (Nat.pair a m)) :
    m ∈ popPartialEval O (.rfind f) (Nat.pair a m) := by
  rw [popPartialEval_rfind, Nat.unpair_pair]
  simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind, decide_eq_false_iff_not]
  exact ⟨0, ⟨by simpa using hz, fun {i} hi => (Nat.not_lt_zero i hi).elim⟩, by simp⟩

theorem popPartialSearch_step (O : Nat →. Nat) (f : popCode) (a m x r : Nat)
    (hx : x ∈ popPartialEval O f (Nat.pair a m)) (hx0 : x ≠ 0)
    (hr : r ∈ popPartialEval O (.rfind f) (Nat.pair a (m + 1))) :
    r ∈ popPartialEval O (.rfind f) (Nat.pair a m) := by
  rw [popPartialEval_rfind, Nat.unpair_pair] at hr ⊢
  simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind, decide_eq_false_iff_not] at hr ⊢
  obtain ⟨y, ⟨hy, hp⟩, rfl⟩ := hr
  refine ⟨y + 1, ⟨?_, ?_⟩, by omega⟩
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy
  · intro i hi
    cases i with
    | zero => exact ⟨x, by simpa using hx, by simpa using hx0⟩
    | succ i =>
      obtain ⟨v, hv, hv0⟩ := hp (Nat.lt_of_succ_lt_succ hi)
      exact ⟨v, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv, hv0⟩

inductive popPartialExec (O : Nat →. Nat) :
    popCode → Nat → Nat → Nat → List (Nat × Nat) → Prop where
  | zero (n) : popPartialExec O .zero n 0 1 []
  | succ (n) : popPartialExec O .succ n (n + 1) 1 []
  | left (n) : popPartialExec O .left n n.unpair.1 1 []
  | right (n) : popPartialExec O .right n n.unpair.2 1 []
  | oracle {n r} : r ∈ O n → popPartialExec O .oracle n r 0 [(n, r)]
  | pair {f g n x y w v qs ts} :
      popPartialExec O f n x w qs → popPartialExec O g n y v ts →
      popPartialExec O (.pair f g) n (Nat.pair x y) (1 + w + v) (qs ++ ts)
  | comp {f g n x y w v qs ts} :
      popPartialExec O g n x w qs → popPartialExec O f x y v ts →
      popPartialExec O (.comp f g) n y (1 + w + v) (qs ++ ts)
  | precZero {f g a r w qs} : popPartialExec O f a r w qs →
      popPartialExec O (.prec f g) (Nat.pair a 0) r (1 + w) qs
  | precSucc {f g a k x r w v qs ts} :
      popPartialExec O (.prec f g) (Nat.pair a k) x w qs →
      popPartialExec O g (Nat.pair a (Nat.pair k x)) r v ts →
      popPartialExec O (.prec f g) (Nat.pair a (k + 1)) r (1 + w + v) (qs ++ ts)
  | rfindZero {f a m w qs} : popPartialExec O f (Nat.pair a m) 0 w qs →
      popPartialExec O (.rfind f) (Nat.pair a m) m (1 + w) qs
  | rfindStep {f a m x r w v qs ts} :
      popPartialExec O f (Nat.pair a m) x w qs → x ≠ 0 →
      popPartialExec O (.rfind f) (Nat.pair a (m + 1)) r v ts →
      popPartialExec O (.rfind f) (Nat.pair a m) r (1 + w + v) (qs ++ ts)

def popPartialRun (O : Nat →. Nat) (e n r w : Nat) (qs : List (Nat × Nat)) : Prop :=
  popPartialExec O (popDecode e) n r w qs

theorem popPartialExec_sound {O : Nat →. Nat} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs) :
    r ∈ popPartialEval O e n := by
  induction h with
  | zero n => simp [popPartialEval]
  | succ n => simp [popPartialEval]
  | left n => simp [popPartialEval]
  | right n => simp [popPartialEval]
  | oracle hr => exact hr
  | pair hf hg ihf ihg =>
    rw [popPartialEval_pair]
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨_, ihf, _, ihg, rfl⟩
  | comp hg hf ihg ihf => exact (popPartialEval_comp_mem O _ _ _ _).mpr ⟨_, ihg, ihf⟩
  | precZero hf ih => simpa only [popPartialEval_prec_zero] using ih
  | precSucc hp hg ihp ihg =>
    rw [popPartialEval_prec_succ]
    exact Part.mem_bind ihp ihg
  | rfindZero hf ih => exact popPartialSearch_zero O _ _ _ ih
  | rfindStep hf hn ht ihf iht => exact popPartialSearch_step O _ _ _ _ _ ihf hn iht

theorem popPartialExec_search (O : Nat →. Nat) (f : popCode)
    (hf : ∀ n r, r ∈ popPartialEval O f n → ∃ w qs, popPartialExec O f n r w qs)
    (a m y : Nat) (hy : 0 ∈ popPartialEval O f (Nat.pair a (y + m)))
    (hp : ∀ {i}, i < y → ∃ v, v ∈ popPartialEval O f (Nat.pair a (i + m)) ∧ v ≠ 0) :
    ∃ w qs, popPartialExec O (.rfind f) (Nat.pair a m) (y + m) w qs := by
  induction y generalizing m with
  | zero =>
    obtain ⟨w, qs, h⟩ := hf _ _ (by simpa using hy)
    exact ⟨1 + w, qs, by simpa using popPartialExec.rfindZero h⟩
  | succ y ih =>
    obtain ⟨v, hv, hv0⟩ := hp (Nat.succ_pos y)
    obtain ⟨w, qs, hq⟩ := hf _ _ (by simpa using hv)
    obtain ⟨t, ts, ht⟩ := ih (m + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy)
      (fun {i} hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp (Nat.succ_lt_succ hi))
    exact ⟨1 + w + t, qs ++ ts, by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        popPartialExec.rfindStep hq hv0 ht⟩

theorem popPartialExec_complete (O : Nat →. Nat) (e : popCode) (n r : Nat)
    (h : r ∈ popPartialEval O e n) : ∃ w qs, popPartialExec O e n r w qs := by
  induction e generalizing n r with
  | zero =>
    have hr : r = 0 := by simpa [popPartialEval] using h
    subst r
    exact ⟨1, [], .zero n⟩
  | succ =>
    have hr : r = n + 1 := by simpa [popPartialEval] using h
    subst r
    exact ⟨1, [], .succ n⟩
  | left =>
    have hr : r = n.unpair.1 := by simpa [popPartialEval] using h
    subst r
    exact ⟨1, [], .left n⟩
  | right =>
    have hr : r = n.unpair.2 := by simpa [popPartialEval] using h
    subst r
    exact ⟨1, [], .right n⟩
  | oracle => exact ⟨0, [(n, r)], .oracle h⟩
  | pair f g ihf ihg =>
    rw [popPartialEval_pair] at h
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨w, qs, hw⟩ := ihf n x hx
    obtain ⟨v, ts, hv⟩ := ihg n y hy
    exact ⟨1 + w + v, qs ++ ts, .pair hw hv⟩
  | comp f g ihf ihg =>
    obtain ⟨x, hx, hy⟩ := (popPartialEval_comp_mem O f g n r).mp h
    obtain ⟨w, qs, hw⟩ := ihg n x hx
    obtain ⟨v, ts, hv⟩ := ihf x r hy
    exact ⟨1 + w + v, qs ++ ts, .comp hw hv⟩
  | prec f g ihf ihg =>
    suffices hall : ∀ a m r, r ∈ popPartialEval O (.prec f g) (Nat.pair a m) →
        ∃ w qs, popPartialExec O (.prec f g) (Nat.pair a m) r w qs by
      simpa only [Nat.pair_unpair] using hall n.unpair.1 n.unpair.2 r
        (by simpa only [Nat.pair_unpair] using h)
    intro a m
    induction m with
    | zero =>
      intro r hr
      rw [popPartialEval_prec_zero] at hr
      obtain ⟨w, qs, hw⟩ := ihf a r hr
      exact ⟨1 + w, qs, .precZero hw⟩
    | succ m ihm =>
      intro r hr
      rw [popPartialEval_prec_succ] at hr
      obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp hr
      obtain ⟨w, qs, hw⟩ := ihm x hx
      obtain ⟨v, ts, hv⟩ := ihg _ r hy
      exact ⟨1 + w + v, qs ++ ts, .precSucc hw hv⟩
  | rfind f ihf =>
    rw [popPartialEval_rfind] at h
    simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind, decide_eq_false_iff_not] at h
    obtain ⟨y, ⟨hy, hp⟩, rfl⟩ := h
    have hy0 : 0 ∈ popPartialEval O f (Nat.pair n.unpair.1 (y + n.unpair.2)) := by
      simpa using hy
    have hp0 : ∀ {i}, i < y → ∃ v,
        v ∈ popPartialEval O f (Nat.pair n.unpair.1 (i + n.unpair.2)) ∧ v ≠ 0 := by
      intro i hi
      simpa using hp hi
    simpa only [Nat.pair_unpair] using
      popPartialExec_search O f ihf n.unpair.1 n.unpair.2 y hy0 hp0

theorem popPartialRun_iff (O : Nat →. Nat) (e n r : Nat) :
    r ∈ popPartialRawEval O e n ↔ ∃ w qs, popPartialRun O e n r w qs :=
  ⟨popPartialExec_complete O (popDecode e) n r,
    fun ⟨_, _, h⟩ => popPartialExec_sound h⟩

theorem popPartialBool_eval (A : Nat → Bool) (e : popCode) (n : Nat) :
    popPartialEval (pco14OracleFn A) e n = pco14Eval A (popEncode e) n := by
  induction e generalizing n with
  | zero => simp [popPartialEval, popEncode]
  | succ => simp [popPartialEval, popEncode]
  | left => simp [popPartialEval, popEncode]
  | right => simp [popPartialEval, popEncode]
  | oracle => simp [popPartialEval, popEncode, pco14OracleFn]
  | pair f g ihf ihg => simp only [popPartialEval_pair, popEncode, pco14Eval_pair, ihf, ihg]
  | comp f g ihf ihg =>
    rw [popPartialEval_comp, popEncode, pco14Eval_comp, ihg, funext ihf]
  | prec f g ihf ihg =>
    simp only [popPartialEval_prec, popEncode, pco14Eval_prec, Nat.unpaired, ihf, ihg]
  | rfind f ihf =>
    simp only [popPartialEval_rfind, popEncode, pco14Eval_rfind, ihf]

theorem popPartialRaw_bool (A : Nat → Bool) (e n : Nat) :
    popPartialRawEval (pco14OracleFn A) e n = pco14Eval A e n := by
  simpa only [popPartialRawEval, popEncode_decode] using popPartialBool_eval A (popDecode e) n

theorem popPartialExec_of_bool {A : Nat → Bool} {e : popCode} {n r w : Nat}
    {qs : List Nat} (h : popExec A e n r w qs) :
    popPartialExec (pco14OracleFn A) e n r w (qs.map (fun a => (a, popBit A a))) := by
  induction h with
  | zero n => exact .zero n
  | succ n => exact .succ n
  | left n => exact .left n
  | right n => exact .right n
  | oracle n =>
    exact .oracle (by simp [pco14OracleFn, popBit])
  | pair hf hg ihf ihg => simpa only [List.map_append] using popPartialExec.pair ihf ihg
  | comp hg hf ihg ihf => simpa only [List.map_append] using popPartialExec.comp ihg ihf
  | precZero hf ih => exact .precZero ih
  | precSucc hp hg ihp ihg => simpa only [List.map_append] using popPartialExec.precSucc ihp ihg
  | rfindZero hf ih => exact .rfindZero ih
  | rfindStep hf hn ht ihf iht =>
    simpa only [List.map_append] using popPartialExec.rfindStep ihf hn iht

theorem popPartialExec_to_bool {A : Nat → Bool} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec (pco14OracleFn A) e n r w qs) :
    popExec A e n r w (qs.map Prod.fst) := by
  induction h with
  | zero n => exact .zero n
  | succ n => exact .succ n
  | left n => exact .left n
  | right n => exact .right n
  | @oracle n r hr =>
    have he : r = popBit A n := by simpa [pco14OracleFn, popBit] using hr
    subst r
    exact .oracle n
  | pair hf hg ihf ihg => simpa only [List.map_append] using popExec.pair ihf ihg
  | comp hg hf ihg ihf => simpa only [List.map_append] using popExec.comp ihg ihf
  | precZero hf ih => exact .precZero ih
  | precSucc hp hg ihp ihg => simpa only [List.map_append] using popExec.precSucc ihp ihg
  | rfindZero hf ih => exact .rfindZero ih
  | rfindStep hf hn ht ihf iht => simpa only [List.map_append] using popExec.rfindStep ihf hn iht

def popPartialAnswers (O : Nat →. Nat) (qs : List (Nat × Nat)) : Prop :=
  ∀ p, p ∈ qs → p.2 ∈ O p.1

theorem popPartialExec_answers {O : Nat →. Nat} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs) : popPartialAnswers O qs := by
  induction h with
  | zero n => intro p hp; cases hp
  | succ n => intro p hp; cases hp
  | left n => intro p hp; cases hp
  | right n => intro p hp; cases hp
  | oracle hr =>
    intro p hp
    have he := List.mem_singleton.mp hp
    subst p
    exact hr
  | pair hf hg ihf ihg =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihf p hp
    · exact ihg p hp
  | comp hg hf ihg ihf =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihg p hp
    · exact ihf p hp
  | precZero hf ih => exact ih
  | precSucc hp hg ihp ihg =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihp p hp
    · exact ihg p hp
  | rfindZero hf ih => exact ih
  | rfindStep hf hn ht ihf iht =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ihf p hp
    · exact iht p hp

theorem popPartialBool_answers (A : Nat → Bool) (qs : List (Nat × Nat))
    (h : popPartialAnswers (pco14OracleFn A) qs) :
    qs = (qs.map Prod.fst).map (fun a => (a, popBit A a)) := by
  revert h
  induction qs with
  | nil => intro _; rfl
  | cons p qs ih =>
    intro h
    rcases p with ⟨a, r⟩
    have hr := h (a, r) (by simp)
    have he : r = popBit A a := by simpa [pco14OracleFn, popBit] using hr
    have ht : popPartialAnswers (pco14OracleFn A) qs := fun p hp => h p (by simp [hp])
    rw [he]
    exact congrArg (List.cons (a, popBit A a)) (ih ht)

/-- Exact counted compatibility, including the recorded Boolean answer values. -/
theorem popPartialExec_bool_iff (A : Nat → Bool) (e : popCode) (n r w : Nat)
    (qs : List (Nat × Nat)) :
    popPartialExec (pco14OracleFn A) e n r w qs ↔
      popExec A e n r w (qs.map Prod.fst) ∧ popPartialAnswers (pco14OracleFn A) qs := by
  constructor
  · intro h
    exact ⟨popPartialExec_to_bool h, popPartialExec_answers h⟩
  · rintro ⟨h, hqs⟩
    have ht := popPartialExec_of_bool h
    rw [← popPartialBool_answers A qs hqs] at ht
    exact ht

def popPartialExt (O P : Nat →. Nat) : Prop := ∀ n r, r ∈ O n → r ∈ P n

theorem popPartialExec_mono {O P : Nat →. Nat} (hOP : popPartialExt O P)
    {e : popCode} {n r w : Nat} {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs) :
    popPartialExec P e n r w qs := by
  induction h with
  | zero n => exact .zero n
  | succ n => exact .succ n
  | left n => exact .left n
  | right n => exact .right n
  | oracle hr => exact .oracle (hOP _ _ hr)
  | pair hf hg ihf ihg => exact .pair ihf ihg
  | comp hg hf ihg ihf => exact .comp ihg ihf
  | precZero hf ih => exact .precZero ih
  | precSucc hp hg ihp ihg => exact .precSucc ihp ihg
  | rfindZero hf ih => exact .rfindZero ih
  | rfindStep hf hn ht ihf iht => exact .rfindStep ihf hn iht

theorem popPartialEval_mono {O P : Nat →. Nat} (hOP : popPartialExt O P)
    (e : popCode) (n r : Nat) (h : r ∈ popPartialEval O e n) :
    r ∈ popPartialEval P e n := by
  obtain ⟨w, qs, hr⟩ := popPartialExec_complete O e n r h
  exact popPartialExec_sound (popPartialExec_mono hOP hr)

end TreeCalculus.Bridge
