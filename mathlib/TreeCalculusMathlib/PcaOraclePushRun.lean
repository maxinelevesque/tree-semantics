/-
# Counted execution of the original oracle programs

Rules, rather than a desired correctness/cost field, generate executions.
Ordinary leaves and structural transitions cost one. A query costs zero
ordinary work and appends its actual argument; an explicit tariff charges
queries separately. Pair evaluates left then right; composition evaluates
its argument program first. Search retains every defined nonzero prefix.

`popRun_iff` is erasure and finite lifting for the ACTUAL pco14 evaluator,
on all raw programs. Its proof includes primitive recursion and minimization.

Not proved here. These counts are an abstract oracle machine convention, not
bit time, allocation, peak memory, or physical execution of a noncomputable
oracle. A terminating trace gives no time bound for a divergent computation.
-/
import TreeCalculusMathlib.PcaOraclePushCode

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popBit (A : Nat → Bool) (n : Nat) : Nat := if A n then 1 else 0

inductive popExec (A : Nat → Bool) : popCode → Nat → Nat → Nat → List Nat → Prop where
  | zero (n) : popExec A .zero n 0 1 []
  | succ (n) : popExec A .succ n (n + 1) 1 []
  | left (n) : popExec A .left n n.unpair.1 1 []
  | right (n) : popExec A .right n n.unpair.2 1 []
  | oracle (n) : popExec A .oracle n (popBit A n) 0 [n]
  | pair {f g n x y w v qs ts} :
      popExec A f n x w qs → popExec A g n y v ts →
      popExec A (.pair f g) n (Nat.pair x y) (1 + w + v) (qs ++ ts)
  | comp {f g n x y w v qs ts} :
      popExec A g n x w qs → popExec A f x y v ts →
      popExec A (.comp f g) n y (1 + w + v) (qs ++ ts)
  | precZero {f g a r w qs} : popExec A f a r w qs →
      popExec A (.prec f g) (Nat.pair a 0) r (1 + w) qs
  | precSucc {f g a k x r w v qs ts} :
      popExec A (.prec f g) (Nat.pair a k) x w qs →
      popExec A g (Nat.pair a (Nat.pair k x)) r v ts →
      popExec A (.prec f g) (Nat.pair a (k + 1)) r (1 + w + v) (qs ++ ts)
  | rfindZero {f a m w qs} : popExec A f (Nat.pair a m) 0 w qs →
      popExec A (.rfind f) (Nat.pair a m) m (1 + w) qs
  | rfindStep {f a m x r w v qs ts} :
      popExec A f (Nat.pair a m) x w qs → x ≠ 0 →
      popExec A (.rfind f) (Nat.pair a (m + 1)) r v ts →
      popExec A (.rfind f) (Nat.pair a m) r (1 + w + v) (qs ++ ts)

def popRun (A : Nat → Bool) (e n r w : Nat) (qs : List Nat) : Prop :=
  popExec A (popDecode e) n r w qs

@[simp] theorem popRun_encode (A : Nat → Bool) (c : popCode) (n r w : Nat)
    (qs : List Nat) : popRun A (popEncode c) n r w qs ↔ popExec A c n r w qs := by
  simp [popRun]

theorem popExec_sound {A : Nat → Bool} {e : popCode} {n r w : Nat} {qs : List Nat}
    (h : popExec A e n r w qs) : r ∈ pco14Eval A (popEncode e) n := by
  induction h with
  | zero n => simp [popEncode]
  | succ n => simp [popEncode]
  | left n => simp [popEncode]
  | right n => simp [popEncode]
  | oracle n => simp [popEncode, popBit]
  | pair hf hg ihf ihg =>
    rw [popEncode, pco14Eval_pair]
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff,
      Part.mem_map_iff]
    exact ⟨_, ihf, _, ihg, rfl⟩
  | comp hg hf ihg ihf =>
    exact (pco14Eval_comp_mem A _ _ _ _).mpr ⟨_, ihg, ihf⟩
  | precZero hf ih =>
    simpa only [popEncode, pco14Eval_prec_zero] using ih
  | precSucc hp hg ihp ihg =>
    rw [popEncode, pco14Eval_prec_succ]
    exact Part.mem_bind ihp ihg
  | rfindZero hf ih => exact pco14Rfind_zero A _ _ _ ih
  | rfindStep hf hn ht ihf iht => exact pco14Rfind_step A _ _ _ _ _ ihf hn iht

theorem popRun_sound {A : Nat → Bool} {e n r w : Nat} {qs : List Nat}
    (h : popRun A e n r w qs) : pco14App A e n r := by
  have hs := popExec_sound h
  simpa [pco14App] using hs

/-- Lifting minimization explicitly builds the finite nonzero prefix. -/
theorem popExec_search (A : Nat → Bool) (f : popCode)
    (hf : ∀ n r, r ∈ pco14Eval A (popEncode f) n →
      ∃ w qs, popExec A f n r w qs)
    (a m y : Nat)
    (hy : 0 ∈ pco14Eval A (popEncode f) (Nat.pair a (y + m)))
    (hp : ∀ {i}, i < y → ∃ v,
      v ∈ pco14Eval A (popEncode f) (Nat.pair a (i + m)) ∧ v ≠ 0) :
    ∃ w qs, popExec A (.rfind f) (Nat.pair a m) (y + m) w qs := by
  induction y generalizing m with
  | zero =>
    obtain ⟨w, qs, h⟩ := hf _ _ (by simpa using hy)
    exact ⟨1 + w, qs, by simpa using popExec.rfindZero h⟩
  | succ y ih =>
    obtain ⟨v, hv, hv0⟩ := hp (Nat.succ_pos y)
    obtain ⟨w, qs, hq⟩ := hf _ _ (by simpa using hv)
    obtain ⟨t, ts, ht⟩ := ih (m + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy)
      (fun {i} hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp (Nat.succ_lt_succ hi))
    exact ⟨1 + w + t, qs ++ ts, by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        popExec.rfindStep hq hv0 ht⟩

/-- Every finite value of the original semantics has an actual counted run. -/
theorem popExec_complete (A : Nat → Bool) (e : popCode) (n r : Nat)
    (h : r ∈ pco14Eval A (popEncode e) n) : ∃ w qs, popExec A e n r w qs := by
  induction e generalizing n r with
  | zero =>
    have hr : r = 0 := by simpa [popEncode] using h
    subst r
    exact ⟨1, [], .zero n⟩
  | succ =>
    have hr : r = n + 1 := by simpa [popEncode] using h
    subst r
    exact ⟨1, [], .succ n⟩
  | left =>
    have hr : r = n.unpair.1 := by simpa [popEncode] using h
    subst r
    exact ⟨1, [], .left n⟩
  | right =>
    have hr : r = n.unpair.2 := by simpa [popEncode] using h
    subst r
    exact ⟨1, [], .right n⟩
  | oracle =>
    have hr : r = popBit A n := by simpa [popEncode, popBit] using h
    subst r
    exact ⟨0, [n], .oracle n⟩
  | pair f g ihf ihg =>
    rw [popEncode, pco14Eval_pair] at h
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff,
      Part.mem_map_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨w, qs, hw⟩ := ihf n x hx
    obtain ⟨v, ts, hv⟩ := ihg n y hy
    exact ⟨1 + w + v, qs ++ ts, .pair hw hv⟩
  | comp f g ihf ihg =>
    obtain ⟨x, hx, hy⟩ := (pco14Eval_comp_mem A _ _ n r).mp h
    obtain ⟨w, qs, hw⟩ := ihg n x hx
    obtain ⟨v, ts, hv⟩ := ihf x r hy
    exact ⟨1 + w + v, qs ++ ts, .comp hw hv⟩
  | prec f g ihf ihg =>
    suffices hall : ∀ a m r,
        r ∈ pco14Eval A (popEncode (.prec f g)) (Nat.pair a m) →
        ∃ w qs, popExec A (.prec f g) (Nat.pair a m) r w qs by
      simpa only [Nat.pair_unpair] using hall n.unpair.1 n.unpair.2 r
        (by simpa only [Nat.pair_unpair] using h)
    intro a m
    induction m with
    | zero =>
      intro r hr
      rw [popEncode, pco14Eval_prec_zero] at hr
      obtain ⟨w, qs, hw⟩ := ihf a r hr
      exact ⟨1 + w, qs, .precZero hw⟩
    | succ m ihm =>
      intro r hr
      rw [popEncode, pco14Eval_prec_succ] at hr
      obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp hr
      obtain ⟨w, qs, hw⟩ := ihm x hx
      obtain ⟨v, ts, hv⟩ := ihg _ r hy
      exact ⟨1 + w + v, qs ++ ts, .precSucc hw hv⟩
  | rfind f ihf =>
    rw [popEncode, pco14Eval_rfind] at h
    simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind,
      decide_eq_false_iff_not] at h
    obtain ⟨y, ⟨hy, hp⟩, rfl⟩ := h
    have hy0 : 0 ∈ pco14Eval A (popEncode f)
        (Nat.pair n.unpair.1 (y + n.unpair.2)) := by simpa using hy
    have hp0 : ∀ {i}, i < y → ∃ v,
        v ∈ pco14Eval A (popEncode f) (Nat.pair n.unpair.1 (i + n.unpair.2)) ∧ v ≠ 0 := by
      intro i hi
      simpa using hp hi
    simpa only [Nat.pair_unpair] using
      popExec_search A f ihf n.unpair.1 n.unpair.2 y hy0 hp0

theorem popRun_complete (A : Nat → Bool) (e n r : Nat) (h : pco14App A e n r) :
    ∃ w qs, popRun A e n r w qs := by
  apply popExec_complete A (popDecode e) n r
  simpa [pco14App] using h

theorem popRun_iff (A : Nat → Bool) (e n r : Nat) :
    pco14App A e n r ↔ ∃ w qs, popRun A e n r w qs :=
  ⟨popRun_complete A e n r, fun ⟨_, _, h⟩ => popRun_sound h⟩

theorem popEvaln_lift (A : Nat → Bool) {k e n r : Nat}
    (h : pco14Evaln A k e n = some r) : ∃ w qs, popRun A e n r w qs :=
  popRun_complete A e n r (pco14Evaln_sound A h)

theorem popRun_finite_stage {A : Nat → Bool} {e n r w : Nat} {qs : List Nat}
    (h : popRun A e n r w qs) : ∃ k, pco14Evaln A k e n = some r :=
  pco14Evaln_exists A e n r (popRun_sound h)

/-- The actual transcript is sufficient: no answers outside it are inspected. -/
theorem popExec_trace_agree {A B : Nat → Bool} {e : popCode} {n r w : Nat} {qs : List Nat}
    (h : popExec A e n r w qs) (hAB : ∀ a, a ∈ qs → A a = B a) :
    popExec B e n r w qs := by
  revert hAB
  induction h with
  | zero n => intro _; exact .zero n
  | succ n => intro _; exact .succ n
  | left n => intro _; exact .left n
  | right n => intro _; exact .right n
  | oracle n =>
    intro hAB
    simpa only [popBit, hAB n (by simp)] using popExec.oracle (A := B) n
  | pair hf hg ihf ihg =>
    intro hAB
    exact .pair (ihf (fun a ha => hAB a (by simp [ha])))
      (ihg (fun a ha => hAB a (by simp [ha])))
  | comp hg hf ihg ihf =>
    intro hAB
    exact .comp (ihg (fun a ha => hAB a (by simp [ha])))
      (ihf (fun a ha => hAB a (by simp [ha])))
  | precZero hf ih => intro hAB; exact .precZero (ih hAB)
  | precSucc hp hg ihp ihg =>
    intro hAB
    exact .precSucc (ihp (fun a ha => hAB a (by simp [ha])))
      (ihg (fun a ha => hAB a (by simp [ha])))
  | rfindZero hf ih => intro hAB; exact .rfindZero (ih hAB)
  | rfindStep hf hn ht ihf iht =>
    intro hAB
    exact .rfindStep (ihf (fun a ha => hAB a (by simp [ha]))) hn
      (iht (fun a ha => hAB a (by simp [ha])))

theorem popExec_no_queries {A B : Nat → Bool} {e : popCode} {n r w : Nat}
    (h : popExec A e n r w []) : popExec B e n r w [] :=
  popExec_trace_agree h (by intro a ha; cases ha)

/-- The caller specifies what answering each actual oracle query costs. -/
def popBill (tariff : Nat → Nat) (w : Nat) (qs : List Nat) : Nat :=
  w + (qs.map tariff).sum

@[simp] theorem popBill_nil (tariff : Nat → Nat) (w : Nat) : popBill tariff w [] = w := rfl

theorem popBill_append (tariff : Nat → Nat) (w v : Nat) (qs ts : List Nat) :
    popBill tariff (w + v) (qs ++ ts) = popBill tariff w qs + popBill tariff v ts := by
  simp [popBill, List.map_append, List.sum_append, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

theorem popBill_unit (w : Nat) (qs : List Nat) : popBill (fun _ => 1) w qs = w + qs.length := by
  induction qs with
  | nil => rfl
  | cons a qs ih =>
    simp only [popBill, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

end TreeCalculus.Bridge
