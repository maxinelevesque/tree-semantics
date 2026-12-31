/-
# Substitution with blocking partial queries and answered-call ledgers

The supplied oracle implementation must agree as a WHOLE partial result to
obtain divergence reflection. Finite forward translation has a weaker local
contract: actual implementation runs for the source's answered calls suffice.
`popPartialService_compose` composes those actual finite ledgers exactly,
including calls made by the implementation itself. The raw compiler remains
the accepted pco15Subst on all indices; no new compiler is assumed correct.

Not proved here. No uniform algorithm chooses a partial implementation from
a semantic proposition. No partial-oracle PCA classification, execution of
arbitrary mathematical oracles, time bound for blocked queries, or tree
runtime bound follows.
-/
import TreeCalculusMathlib.PcaOraclePushPartial

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popPartialRealizes (O P : Nat →. Nat) (q : popCode) : Prop :=
  ∀ n, popPartialEval P q n = O n

theorem popPartialSubst_eval {O P : Nat →. Nat} (q : popCode)
    (hq : popPartialRealizes O P q) (e : popCode) (n : Nat) :
    popPartialEval P (popSubst q e) n = popPartialEval O e n := by
  induction e generalizing n with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | oracle => exact hq n
  | pair f g ihf ihg => simp only [popSubst, popPartialEval_pair, ihf, ihg]
  | comp f g ihf ihg =>
    rw [popSubst, popPartialEval_comp, popPartialEval_comp, ihg, funext ihf]
  | prec f g ihf ihg => simp only [popSubst, popPartialEval_prec, ihf, ihg]
  | rfind f ihf => simp only [popSubst, popPartialEval_rfind, ihf]

theorem popPartialSubst_raw (O P : Nat →. Nat) (q e n : Nat)
    (hq : ∀ a, popPartialRawEval P q a = O a) :
    popPartialRawEval P (pco15Subst q e) n = popPartialRawEval O e n := by
  simpa only [popPartialRawEval, popDecode_subst] using
    popPartialSubst_eval (popDecode q) hq (popDecode e) n

theorem popPartialCompose_correct {O P R : Nat →. Nat} (q s : popCode)
    (hq : popPartialRealizes O P q) (hs : popPartialRealizes P R s) :
    popPartialRealizes O R (popSubst s q) := by
  intro n
  rw [popPartialSubst_eval s hs, hq]

theorem popPartialSubst_diverges {O P : Nat →. Nat} (q : popCode)
    (hq : popPartialRealizes O P q) (e : popCode) (n : Nat) :
    (¬ ∃ r, r ∈ popPartialEval P (popSubst q e) n) ↔
      (¬ ∃ r, r ∈ popPartialEval O e n) := by
  rw [popPartialSubst_eval q hq]

inductive popPartialService (P : Nat →. Nat) (q : popCode) :
    List (Nat × Nat) → Nat → List (Nat × Nat) → Prop where
  | nil : popPartialService P q [] 0 []
  | cons {a r rs w v qs ts} : popPartialExec P q a r w qs →
      popPartialService P q rs v ts →
      popPartialService P q ((a, r) :: rs) (w + v) (qs ++ ts)

theorem popPartialService_append {P : Nat →. Nat} {q : popCode}
    {as bs : List (Nat × Nat)} {w v : Nat} {qs ts : List (Nat × Nat)}
    (h : popPartialService P q as w qs) (h' : popPartialService P q bs v ts) :
    popPartialService P q (as ++ bs) (w + v) (qs ++ ts) := by
  induction h with
  | nil => simpa using h'
  | cons hrun htail ih =>
    simpa only [List.cons_append, Nat.add_assoc, List.append_assoc] using
      popPartialService.cons hrun ih

theorem popPartialService_split {P : Nat →. Nat} {q : popCode}
    {as bs : List (Nat × Nat)} {w : Nat} {qs : List (Nat × Nat)}
    (h : popPartialService P q (as ++ bs) w qs) :
    ∃ v ts u us, popPartialService P q as v ts ∧ popPartialService P q bs u us ∧
      w = v + u ∧ qs = ts ++ us := by
  induction as generalizing w qs with
  | nil => exact ⟨0, [], w, qs, .nil, h, by simp, by simp⟩
  | cons a as ih =>
    cases h with
    | cons hrun htail =>
      obtain ⟨v, ts, u, us, hfirst, hlast, he, hqs⟩ := ih htail
      subst_vars
      exact ⟨_, _, u, us, .cons hrun hfirst, hlast, by omega, by simp [List.append_assoc]⟩

/-- The finite contract does not inspect q at unqueried source arguments. -/
theorem popPartialSubst_service {O P : Nat →. Nat} (q : popCode)
    {e : popCode} {n r w : Nat} {as : List (Nat × Nat)} (h : popPartialExec O e n r w as)
    {v : Nat} {ts : List (Nat × Nat)} (hs : popPartialService P q as v ts) :
    popPartialExec P (popSubst q e) n r (w + v) ts := by
  revert v ts
  induction h with
  | zero n => intro v ts hs; cases hs; simpa [popSubst] using popPartialExec.zero (O := P) n
  | succ n => intro v ts hs; cases hs; simpa [popSubst] using popPartialExec.succ (O := P) n
  | left n => intro v ts hs; cases hs; simpa [popSubst] using popPartialExec.left (O := P) n
  | right n => intro v ts hs; cases hs; simpa [popSubst] using popPartialExec.right (O := P) n
  | oracle hr =>
    intro v ts hs
    cases hs with
    | cons hrun htail => cases htail; simpa [popSubst] using hrun
  | pair hf hg ihf ihg =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popPartialService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_left_comm] using
      popPartialExec.pair (ihf (v := u) (ts := us) hs1) (ihg (v := t) (ts := tt) hs2)
  | comp hg hf ihg ihf =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popPartialService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_left_comm] using
      popPartialExec.comp (ihg (v := u) (ts := us) hs1) (ihf (v := t) (ts := tt) hs2)
  | @precZero f g a r w qs hf ih =>
    intro v ts hs
    simpa [popSubst, Nat.add_assoc] using
      popPartialExec.precZero (g := popSubst q g) (ih (v := v) (ts := ts) hs)
  | precSucc hp hg ihp ihg =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popPartialService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_left_comm] using
      popPartialExec.precSucc (ihp (v := u) (ts := us) hs1) (ihg (v := t) (ts := tt) hs2)
  | rfindZero hf ih =>
    intro v ts hs
    simpa [popSubst, Nat.add_assoc] using popPartialExec.rfindZero (ih (v := v) (ts := ts) hs)
  | rfindStep hf hn ht ihf iht =>
    intro v ts hs
    obtain ⟨u, us, t, tt, hs1, hs2, rfl, rfl⟩ := popPartialService_split hs
    simpa [popSubst, Nat.add_assoc, Nat.add_left_comm] using
      popPartialExec.rfindStep (ihf (v := u) (ts := us) hs1) hn (iht (v := t) (ts := tt) hs2)

theorem popPartialService_exists {O P : Nat →. Nat} (q : popCode)
    (hq : popPartialRealizes O P q) (as : List (Nat × Nat)) (ha : popPartialAnswers O as) :
    ∃ v ts, popPartialService P q as v ts := by
  revert ha
  induction as with
  | nil => intro _; exact ⟨0, [], .nil⟩
  | cons p as ih =>
    intro ha
    rcases p with ⟨a, r⟩
    have har : r ∈ popPartialEval P q a := by rw [hq a]; exact ha (a, r) (by simp)
    obtain ⟨w, qs, hw⟩ := popPartialExec_complete P q a r har
    obtain ⟨v, ts, ht⟩ := ih (fun p hp => ha p (by simp [hp]))
    exact ⟨w + v, qs ++ ts, .cons hw ht⟩

theorem popPartialSubst_run {O P : Nat →. Nat} (q : popCode)
    (hq : popPartialRealizes O P q) {e : popCode} {n r w : Nat} {as : List (Nat × Nat)}
    (h : popPartialExec O e n r w as) : ∃ v ts,
    popPartialService P q as v ts ∧ popPartialExec P (popSubst q e) n r (w + v) ts := by
  obtain ⟨v, ts, hs⟩ := popPartialService_exists q hq as (popPartialExec_answers h)
  exact ⟨v, ts, hs, popPartialSubst_service q h hs⟩

/-- The same answered-call ledger for ALL accepted raw indices. -/
theorem popPartialSubst_raw_run (O P : Nat →. Nat) (q : Nat)
    (hq : ∀ a, popPartialRawEval P q a = O a) {e n r w : Nat} {as : List (Nat × Nat)}
    (h : popPartialRun O e n r w as) : ∃ v ts,
      popPartialService P (popDecode q) as v ts ∧
      popPartialRun P (pco15Subst q e) n r (w + v) ts := by
  obtain ⟨v, ts, hs, ht⟩ := popPartialSubst_run (popDecode q) hq h
  exact ⟨v, ts, hs, by simpa only [popPartialRun, popDecode_subst] using ht⟩

/-- Flattening two actual service ledgers charges both stages exactly. -/
theorem popPartialService_compose {P R : Nat →. Nat} (q s : popCode)
    {as bs cs : List (Nat × Nat)} {v t : Nat}
    (hq : popPartialService P q as v bs) (hs : popPartialService R s bs t cs) :
    popPartialService R (popSubst s q) as (v + t) cs := by
  induction hq generalizing t cs with
  | nil => cases hs; exact .nil
  | cons hrun htail ih =>
    obtain ⟨u, us, z, zs, hs1, hs2, rfl, rfl⟩ := popPartialService_split hs
    have hr := popPartialSubst_service s hrun hs1
    have ht := ih (t := z) (cs := zs) hs2
    simpa [Nat.add_assoc, Nat.add_left_comm] using
      popPartialService.cons hr ht

theorem popPartialSubst_staged {O P R : Nat →. Nat} (q s : popCode)
    (hq : popPartialRealizes O P q) (hs : popPartialRealizes P R s)
    {e : popCode} {n r w : Nat} {as : List (Nat × Nat)} (h : popPartialExec O e n r w as) :
    ∃ v bs t cs, popPartialService P q as v bs ∧ popPartialService R s bs t cs ∧
      popPartialService R (popSubst s q) as (v + t) cs ∧
      popPartialExec R (popSubst (popSubst s q) e) n r (w + v + t) cs := by
  obtain ⟨v, bs, hqservice, hP⟩ := popPartialSubst_run q hq h
  obtain ⟨t, cs, hsservice, hR⟩ := popPartialSubst_run s hs hP
  exact ⟨v, bs, t, cs, hqservice, hsservice,
    popPartialService_compose q s hqservice hsservice,
    by simpa only [popSubst_composition] using hR⟩

theorem popPartialSubst_raw_staged (O P R : Nat →. Nat) (q s : Nat)
    (hq : ∀ a, popPartialRawEval P q a = O a)
    (hs : ∀ a, popPartialRawEval R s a = P a)
    {e n r w : Nat} {as : List (Nat × Nat)} (h : popPartialRun O e n r w as) :
    ∃ v bs t cs, popPartialService P (popDecode q) as v bs ∧
      popPartialService R (popDecode s) bs t cs ∧
      popPartialService R (popDecode (pco15Subst s q)) as (v + t) cs ∧
      popPartialRun R (pco15Subst (pco15Subst s q) e) n r (w + v + t) cs := by
  simpa only [popPartialRun, popDecode_subst] using
    popPartialSubst_staged (popDecode q) (popDecode s) hq hs h

def popPartialBill (tariff : Nat × Nat → Nat) (w : Nat) (qs : List (Nat × Nat)) : Nat :=
  w + (qs.map tariff).sum

theorem popPartialBill_append (tariff : Nat × Nat → Nat) (w v : Nat)
    (qs ts : List (Nat × Nat)) :
    popPartialBill tariff (w + v) (qs ++ ts) =
      popPartialBill tariff w qs + popPartialBill tariff v ts := by
  simp [popPartialBill, List.map_append, List.sum_append,
    Nat.add_assoc, Nat.add_left_comm]

theorem popPartialService_bound {P : Nat →. Nat} {q : popCode}
    (tariff budget : Nat × Nat → Nat)
    (hb : ∀ a r w qs, popPartialExec P q a r w qs → popPartialBill tariff w qs ≤ budget (a, r))
    {as qs : List (Nat × Nat)} {v : Nat} (h : popPartialService P q as v qs) :
    popPartialBill tariff v qs ≤ (as.map budget).sum := by
  induction h with
  | nil => simp [popPartialBill]
  | cons hrun htail ih =>
    rw [popPartialBill_append]
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (hb _ _ _ _ hrun) ih

theorem popPartialSubst_budget {O P : Nat →. Nat} (q : popCode)
    (hq : popPartialRealizes O P q) (tariff budget : Nat × Nat → Nat)
    (hb : ∀ a r w qs, popPartialExec P q a r w qs → popPartialBill tariff w qs ≤ budget (a, r))
    {e : popCode} {n r w : Nat} {as : List (Nat × Nat)} (h : popPartialExec O e n r w as) :
    ∃ v ts, popPartialExec P (popSubst q e) n r (w + v) ts ∧
      popPartialBill tariff (w + v) ts ≤ w + (as.map budget).sum := by
  obtain ⟨v, ts, hservice, hrun⟩ := popPartialSubst_run q hq h
  refine ⟨v, ts, hrun, ?_⟩
  have hb' := popPartialService_bound tariff budget hb hservice
  unfold popPartialBill at *
  omega

end TreeCalculus.Bridge
