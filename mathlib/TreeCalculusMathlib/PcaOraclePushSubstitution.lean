/-
# Actual query-service ledgers for the accepted substitution compiler

Each service constructor contains an actual counted run of the supplied
implementation at the corresponding source query argument. The substitution
theorem derives target work and trace by induction on execution rules; it
does not assume a compiler-cost field. Recursive and minimizing executions
are included. The tariff corollary can charge a nonuniform oracle model.

Not proved here. Finite lifting is existential mathematics about the finite
trace, not an algorithm choosing programs from arbitrary semantic Prop.
No time assertion is made about divergence or physical oracle execution.
-/
import TreeCalculusMathlib.PcaOraclePushRun
import TreeCalculusMathlib.PcaOraclePushWitness

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

inductive popService (A B : Nat → Bool) (q : popCode) :
    List Nat → Nat → List Nat → Prop where
  | nil : popService A B q [] 0 []
  | cons {a as w v qs ts} : popExec B q a (popBit A a) w qs →
      popService A B q as v ts → popService A B q (a :: as) (w + v) (qs ++ ts)

theorem popService_append {A B : Nat → Bool} {q : popCode}
    {as bs : List Nat} {w v : Nat} {qs ts : List Nat}
    (h : popService A B q as w qs) (h' : popService A B q bs v ts) :
    popService A B q (as ++ bs) (w + v) (qs ++ ts) := by
  induction h with
  | nil => simpa using h'
  | cons hrun htail ih =>
    simpa only [List.cons_append, Nat.add_assoc, List.append_assoc] using
      popService.cons hrun ih

theorem popService_bound {A B : Nat → Bool} {q : popCode}
    (tariff budget : Nat → Nat)
    (hb : ∀ a w qs, popExec B q a (popBit A a) w qs → popBill tariff w qs ≤ budget a)
    {as : List Nat} {w : Nat} {qs : List Nat} (h : popService A B q as w qs) :
    popBill tariff w qs ≤ (as.map budget).sum := by
  induction h with
  | nil => simp [popBill]
  | cons hrun htail ih =>
    rw [popBill_append]
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (hb _ _ _ hrun) ih

theorem popService_split {A B : Nat → Bool} {q : popCode}
    {as bs : List Nat} {w : Nat} {qs : List Nat} (h : popService A B q (as ++ bs) w qs) :
    ∃ v ts u us, popService A B q as v ts ∧ popService A B q bs u us ∧
      w = v + u ∧ qs = ts ++ us := by
  induction as generalizing w qs with
  | nil => exact ⟨0, [], w, qs, .nil, h, by simp, by simp⟩
  | cons a as ih =>
    cases h with
    | cons hrun htail =>
      obtain ⟨v, ts, u, us, hfirst, hlast, he, hqs⟩ := ih htail
      subst_vars
      exact ⟨_, _, u, us, .cons hrun hfirst, hlast,
        by omega, by simp [List.append_assoc]⟩

/-- Finite service suffices: correctness of q at unqueried inputs is irrelevant
to this run. All cost and trace conclusions are derived from execution rules. -/
theorem popExec_subst_service {A B : Nat → Bool} (q : popCode)
    {e : popCode} {n r w : Nat} {as : List Nat} (h : popExec A e n r w as)
    {v : Nat} {ts : List Nat} (hs : popService A B q as v ts) :
    popExec B (popSubst q e) n r (w + v) ts := by
  revert v ts
  induction h with
  | zero n => intro v ts hs; cases hs; simpa [popSubst] using popExec.zero (A := B) n
  | succ n => intro v ts hs; cases hs; simpa [popSubst] using popExec.succ (A := B) n
  | left n => intro v ts hs; cases hs; simpa [popSubst] using popExec.left (A := B) n
  | right n => intro v ts hs; cases hs; simpa [popSubst] using popExec.right (A := B) n
  | oracle n =>
    intro v ts hs
    cases hs with
    | cons hrun htail => cases htail; simpa [popSubst] using hrun
  | pair hf hg ihf ihg =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      popExec.pair (ihf (v := u) (ts := us) hs1) (ihg (v := t) (ts := tt) hs2)
  | comp hg hf ihg ihf =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      popExec.comp (ihg (v := u) (ts := us) hs1) (ihf (v := t) (ts := tt) hs2)
  | @precZero f g a r w qs hf ih =>
    intro v ts hs
    simpa [popSubst, Nat.add_assoc] using
      popExec.precZero (g := popSubst q g) (ih (v := v) (ts := ts) hs)
  | precSucc hp hg ihp ihg =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      popExec.precSucc (ihp (v := u) (ts := us) hs1) (ihg (v := t) (ts := tt) hs2)
  | rfindZero hf ih =>
    intro v ts hs
    simpa [popSubst, Nat.add_assoc] using popExec.rfindZero (ih (v := v) (ts := ts) hs)
  | rfindStep hf hn ht ihf iht =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      popExec.rfindStep (ihf (v := u) (ts := us) hs1) hn (iht (v := t) (ts := tt) hs2)

/-- Main constructive finite-run theorem. The implementation is supplied;
its existence is never searched for. Service witnesses account for each call. -/
theorem popExec_subst {A B : Nat → Bool} (q : popCode)
    (hq : popRealizes A B (popEncode q)) {e : popCode} {n r w : Nat} {as : List Nat}
    (h : popExec A e n r w as) : ∃ v ts,
      popService A B q as v ts ∧ popExec B (popSubst q e) n r (w + v) ts := by
  induction h with
  | zero n => exact ⟨0, [], .nil, by simpa [popSubst] using popExec.zero (A := B) n⟩
  | succ n => exact ⟨0, [], .nil, by simpa [popSubst] using popExec.succ (A := B) n⟩
  | left n => exact ⟨0, [], .nil, by simpa [popSubst] using popExec.left (A := B) n⟩
  | right n => exact ⟨0, [], .nil, by simpa [popSubst] using popExec.right (A := B) n⟩
  | oracle n =>
    have he : popBit A n ∈ pco14Eval B (popEncode q) n := by
      rw [hq n]
      exact Part.mem_some _
    obtain ⟨v, ts, ht⟩ := popExec_complete B q n (popBit A n) he
    exact ⟨v, ts, by simpa using popService.cons ht (popService.nil (A := A)),
      by simpa [popSubst] using ht⟩
  | pair hf hg ihf ihg =>
    obtain ⟨v, ts, hs, ht⟩ := ihf
    obtain ⟨v', ts', hs', ht'⟩ := ihg
    exact ⟨v + v', ts ++ ts', popService_append hs hs', by
      simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.pair ht ht'⟩
  | comp hg hf ihg ihf =>
    obtain ⟨v, ts, hs, ht⟩ := ihg
    obtain ⟨v', ts', hs', ht'⟩ := ihf
    exact ⟨v + v', ts ++ ts', popService_append hs hs', by
      simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.comp ht ht'⟩
  | @precZero f g a r w qs hf ih =>
    obtain ⟨v, ts, hs, ht⟩ := ih
    exact ⟨v, ts, hs, by simpa [popSubst, Nat.add_assoc] using popExec.precZero (g := popSubst q g) ht⟩
  | precSucc hp hg ihp ihg =>
    obtain ⟨v, ts, hs, ht⟩ := ihp
    obtain ⟨v', ts', hs', ht'⟩ := ihg
    exact ⟨v + v', ts ++ ts', popService_append hs hs', by
      simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.precSucc ht ht'⟩
  | rfindZero hf ih =>
    obtain ⟨v, ts, hs, ht⟩ := ih
    exact ⟨v, ts, hs, by simpa [popSubst, Nat.add_assoc] using popExec.rfindZero ht⟩
  | rfindStep hf hn ht ihf iht =>
    obtain ⟨v, ts, hs, hu⟩ := ihf
    obtain ⟨v', ts', hs', hu'⟩ := iht
    exact ⟨v + v', ts ++ ts', popService_append hs hs', by
      simpa [popSubst, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        popExec.rfindStep hu hn hu'⟩

/-- Same theorem on the original raw indices and the actual accepted compiler. -/
theorem popSubst_run {A B : Nat → Bool} (q : Nat) (hq : popRealizes A B q)
    {e n r w : Nat} {as : List Nat} (h : popRun A e n r w as) : ∃ v ts,
      popService A B (popDecode q) as v ts ∧ popRun B (pco15Subst q e) n r (w + v) ts := by
  have hq' : popRealizes A B (popEncode (popDecode q)) := by simpa using hq
  obtain ⟨v, ts, hs, ht⟩ := popExec_subst (popDecode q) hq' h
  exact ⟨v, ts, hs, by simpa [popRun] using ht⟩

theorem popSubst_budget {A B : Nat → Bool} (q : Nat) (hq : popRealizes A B q)
    (tariff budget : Nat → Nat)
    (hb : ∀ a w qs, popRun B q a (popBit A a) w qs → popBill tariff w qs ≤ budget a)
    {e n r w : Nat} {as : List Nat} (h : popRun A e n r w as) : ∃ w' ts,
      popRun B (pco15Subst q e) n r w' ts ∧
        popBill tariff w' ts ≤ w + (as.map budget).sum := by
  obtain ⟨v, ts, hs, ht⟩ := popSubst_run q hq h
  refine ⟨w + v, ts, ht, ?_⟩
  have hb' := popService_bound tariff budget hb hs
  unfold popBill at *
  omega

/-- Both stages charge actual calls. The final code is also the direct composite. -/
theorem popSubst_staged_run {A B C : Nat → Bool} (q r : Nat)
    (hq : popRealizes A B q) (hr : popRealizes B C r)
    {e n y w : Nat} {as : List Nat} (h : popRun A e n y w as) :
    ∃ v bs t cs, popService A B (popDecode q) as v bs ∧
      popService B C (popDecode r) bs t cs ∧
      popRun C (pco15Subst (pco15Subst r q) e) n y (w + v + t) cs := by
  obtain ⟨v, bs, hAB, hB⟩ := popSubst_run q hq h
  obtain ⟨t, cs, hBC, hC⟩ := popSubst_run r hr hB
  exact ⟨v, bs, t, cs, hAB, hBC, by
    simpa only [pco15Subst_composition] using hC⟩

/-- Supplying actual per-query runs gives an exact ledger, with no choice of
cost functions by the compiler. This is useful for concrete benchmarks. -/
theorem popExec_subst_exact {A B : Nat → Bool} (q : popCode)
    (work : Nat → Nat) (trace : Nat → List Nat)
    (hq : ∀ a, popExec B q a (popBit A a) (work a) (trace a))
    {e : popCode} {n r w : Nat} {as : List Nat} (h : popExec A e n r w as) :
    popExec B (popSubst q e) n r (w + (as.map work).sum) (as.flatMap trace) := by
  induction h with
  | zero n => simpa [popSubst] using popExec.zero (A := B) n
  | succ n => simpa [popSubst] using popExec.succ (A := B) n
  | left n => simpa [popSubst] using popExec.left (A := B) n
  | right n => simpa [popSubst] using popExec.right (A := B) n
  | oracle n => simpa [popSubst] using hq n
  | pair hf hg ihf ihg =>
    simpa [popSubst, List.map_append, List.sum_append, List.flatMap_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.pair ihf ihg
  | comp hg hf ihg ihf =>
    simpa [popSubst, List.map_append, List.sum_append, List.flatMap_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.comp ihg ihf
  | @precZero f g a r w qs hf ih =>
    simpa [popSubst, Nat.add_assoc] using popExec.precZero (g := popSubst q g) ih
  | precSucc hp hg ihp ihg =>
    simpa [popSubst, List.map_append, List.sum_append, List.flatMap_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.precSucc ihp ihg
  | rfindZero hf ih =>
    simpa [popSubst, Nat.add_assoc] using popExec.rfindZero ih
  | rfindStep hf hn ht ihf iht =>
    simpa [popSubst, List.map_append, List.sum_append, List.flatMap_append,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using popExec.rfindStep ihf hn iht

/-- Producer and later execution refer to the same produced syntax and input. -/
theorem popBuild_then_run {A B : Nat → Bool} (q e : popCode)
    (hq : popRealizes A B (popEncode q)) {n r w : Nat} {as : List Nat}
    (h : popExec A e n r w as) (tariff : Nat → Nat) : ∃ v ts,
      popExec B (popBuild q e).1 n r (w + v) ts ∧
      (popBuild q e).2 + popBill tariff (w + v) ts =
        popSize e + popLeaves e * popSize q + w + popBill tariff v ts := by
  obtain ⟨v, ts, _, ht⟩ := popExec_subst q hq h
  refine ⟨v, ts, by simpa only [popBuild_code] using ht, ?_⟩
  rw [popBuild_work]
  simp [popBill, Nat.add_assoc]

end TreeCalculus.Bridge
