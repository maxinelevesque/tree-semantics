/-
# Induction tokens for the symbolic machine

A claim about a recursive function, "`F` maps every natural to a natural",
cannot be checked by running `F` on a symbol: each unfolding needs the input,
the split leaves a smaller symbol, and the next unfolding needs that one, so
the search ends at its depth bound. disp's confirmer checks such a claim by
induction instead. It runs one layer of the step function, with the recursion
bound to an induction token (`AssumedFn`), and lets the token answer only on
input-derived pieces strictly below the root (`apply_ih`). Here the token is
added to the symbolic machine (`SymMachine`) without a new rule: it is a
function symbol of code `d → Tree`, filled by `F` itself, which is a member of
that code whatever it computes. A call of it is an ordinary call and leaves the
neutral `tok x`. The licence is in the check (`memT`): `tok x` is accepted at
the claim's codomain when `x` is a member of the domain and a proper piece of
the input (`subV`), so its instances are strictly smaller trees. Soundness is
then a well-founded induction on the size of the input. A proof covers every
input of a given size once the claim holds below it, and that is exactly what
the licensed answers assume.

The search here is the confirmer's `search_r`: it re-runs the claim's machine
from the start on each branch's input, splits what a run needs, and after a
symbolic rejection splits the input's first splittable symbol. Its soundness is
proved once (`inSearch_proved`) for any start state that only places the input
(`MkOK`). The fixed point is a closed tree, `fixD step = S (S (K step) (S (K ω)
(K ω))) I`. On `x` it runs `step` on `ω ω`, which evaluates back to `fixD step`,
and applies the result to `x` (`fixD_unfolds`).

* `Unfolds`, `fixD_unfolds`         the fixed point `fixD` (defined in `SymMachine`) unfolds for
                                    disp's evaluator: wherever `fixD step x` finishes,
                                    `step (fixD step)` finishes with some `G`, and `G x` with the
                                    same answer
* `subV`, `subV_size`               a proper piece of a value is smaller in every instance
* `inSearch`, `MkOK`                the search by input, for claims whose start state places the
                                    input
* `inSearch_proved`, `inSearch_refuted`   **the search by input is sound**: for every typed
                                    filling and disp's answers, wherever the start state's
                                    instance finishes, the check's property holds; a refutation is
                                    a ground member that the claim's concrete re-check rejects
* `tokS`, `IH`, `memT`, `memT_sound`   the token, the induction hypothesis (the claim at every
                                    smaller member), and membership with **the induction licence**:
                                    `tok x` is accepted at the codomain when `x` is a member and a
                                    proper piece of the input
* `checkIndV`, `checkInd`           the induction claim: the step applied to the token, then to an
                                    input symbol
* `checkIndV_sound`, `checkInd_sound`   **a proved induction claim holds, by well-founded
                                    induction on the input**: for every function that unfolds the
                                    step, every member of the domain, wherever disp's evaluator
                                    finishes, the answer is in the codomain
* `Code.notMemB`, `checkIndV_refuted`   a refutation is a ground member on which the concrete
                                    function answers a tree outside the codomain (`¬ c.Mem r`), by
                                    a non-membership test complete at data codes and silent at
                                    arrows
* `smStep_progress`, `smRun_fuel_steps`, `smRun_fuel_count`   **fuel**: a live step finishes, counts a
                                    dispatch or makes a call; a run that stops for lack of fuel has
                                    taken that many, so a fuel above the count of one instance
                                    (with calls charged at least one dispatch) never stops a run
                                    for lack of fuel
* `dbl_runs`, `induction_examples`, `dbl_nat`, `dbl_not_bool`   doubling and the identity by
                                    recursion are proved `Nat → Nat` after one split; doubling is
                                    refuted at `Bool` (on `1`) and from `Tree` (on `△ △`); a wrong
                                    base is refuted on `zero`; **a call on a piece that is not
                                    smaller (`λself. self`, `F (n + 1) = F (n + 3)`) is not
                                    licensed and stays `Open`**
* `const_arrow_open`                at an arrow codomain a known function is never taken for a
                                    non-member: `λself. K 0` into `Nat → Nat` stays `Open`
* `dbl_without_token`               without the token, running the fixed point on a symbol ends
                                    for lack of depth (at depths 3 and 6)
* `lamV`, `natRecH`, `natRecV`, `natRec_search`, `natRec_sound`   **a class with a terminating
                                    search**: every `nat_rec z s` (`F 0 = z`, `F (n + 1) = s (F n)`)
                                    with `z` in `c` and `s` in `c → c`, for `c` = `Nat`, `Bool`,
                                    `Tree`, is proved by one search with `z` and `s` as symbols,
                                    which closes after one split at depth 2 and fuel 40

Not proved here. Proofs with token calls are partial correctness, like every
proof with calls: the recursion may diverge. Termination of the search is
proved here for the `nat_rec` class only as the termination of one search over
the class (with `z` and `s` as symbols). `SymTermination` proves depth and fuel
bounds for a class of structurally recursive steps, and that the search on a
member with `z` and `s` known trees may be out of fuel at every fuel budget
(`natRec_member_open`). `smRun_fuel_count` bounds
the fuel by one instance's count only when the run's calls are charged at
least one dispatch each (`charge_pos`: a call of a fork not written `△ △ w`);
the search-level corollary is not stated. The licence is checked when the
answer is judged, not when the token is called: a call on a larger piece runs
(and its answer, if judged, is rejected), where the confirmer is stuck at the
call. The licence is by size and by the pieces the input's known structure
shows; the confirmer's `canon`, which folds `succ (pred^k)` back, is not
needed, since the pieces are read off the substituted input. The search
re-runs from the start after a split, where `SymSearch.smSearch` resumes; a
resumed search would not re-run the work before the split. Only the fixed point
`fixD` is shown to unfold; disp's `fix` is not modelled.
-/
import TreeCalculus.SymSearch

namespace TreeCalculus
namespace Tree
namespace SymM
open Expr

/-! ## A fixed point for disp's evaluator

`fixD` (defined in `SymMachine`, where the declared normalizer parity is built
with it) unfolds: wherever `fixD step x` finishes, so do `step (fixD step)` and
the result applied to `x`, with the same answer. -/

theorem idL_eval (x : Tree) : EvalDisp idL x x 1 := .sk (.stem .leaf x)

theorem ev_bF {V : Type} {ρ : V → Tree} {a b : Expr V} {A B : Tree} (ha : Ev ρ a A) (hb : Ev ρ b B) :
    Ev ρ (bF a b) (.fork A B) :=
  .app (.app (.const _) ha (Eval.leaf _)) hb (Eval.stem _ _)

theorem ev_bS {V : Type} {ρ : V → Tree} {a : Expr V} {A : Tree} (ha : Ev ρ a A) :
    Ev ρ (bS a) (.stem A) :=
  .app (.const _) ha (Eval.leaf _)

/-- `ω ω` evaluates to the fixed point. -/
theorem omegaD_self (step : Tree) : ∃ n, EvalDisp (omegaD step) (omegaD step) (fixD step) n := by
  have h : Eval (omegaD step) (omegaD step) (fixD step) :=
    lam_spec (ev_bF (ev_bS (ev_bF (ev_bS (.const _))
      (ev_bF (ev_bS (ev_bF (.const _) (.var _))) (ev_bF (.const _) (.var _))))) (.const _))
  exact h.evalD.disp

theorem omegaD_nk (step : Tree) : isKLit (omegaD step) = false := rfl

/-- `F` unfolds `step`: wherever disp's evaluator finishes `F x`, it finishes
`step F` with some `G` and `G x` with the same answer. -/
def Unfolds (step F : Tree) : Prop :=
  ∀ x r k, EvalDisp F x r k → ∃ G k1 k2, EvalDisp step F G k1 ∧ EvalDisp G x r k2

theorem fixW_M {w F x mx : Tree} {n : Nat} (hw : isKLit w = false) (hww : ∃ n0, EvalDisp w w F n0)
    (h : EvalDisp (.fork (.stem (.fork .leaf w)) (.fork .leaf w)) x mx n) : mx = F := by
  obtain ⟨n0, h0⟩ := hww
  cases h with
  | sk h1 => cases h1; simp [isKLit] at hw
  | s h1 _ h2 h3 => cases h1; cases h2; exact (h3.det h0).1

theorem fixW_C {step w F x g : Tree} {n : Nat} (hw : isKLit w = false) (hww : ∃ n0, EvalDisp w w F n0)
    (h : EvalDisp (.fork (.stem (.fork .leaf step)) (.fork (.stem (.fork .leaf w)) (.fork .leaf w))) x g n) :
    ∃ k, EvalDisp step F g k := by
  cases h with
  | sk h1 => cases h1; exact ⟨1, .k _ _⟩
  | s h1 _ h2 h3 => cases h1; rw [fixW_M hw hww h2] at h3; exact ⟨_, h3⟩

theorem fixW_unfolds {step w : Tree} (hw : isKLit w = false) (hww : ∃ n0, EvalDisp w w (fixW step w) n0) :
    Unfolds step (fixW step w) := by
  intro x r k h
  have h' := h
  simp only [fixW] at h'
  cases h' with
  | sk h1 =>
    obtain ⟨k1, hs⟩ := fixW_C hw hww h1
    exact ⟨_, k1, 1, hs, .k _ _⟩
  | s h1 _ h2 h3 =>
    obtain ⟨k1, hs⟩ := fixW_C hw hww h1
    obtain ⟨rfl, -⟩ := h2.det (idL_eval x)
    exact ⟨_, k1, _, hs, h3⟩

/-- **The fixed point unfolds.** -/
theorem fixD_unfolds (step : Tree) : Unfolds step (fixD step) :=
  fixW_unfolds (omegaD_nk step) (omegaD_self step)

/-! ## Strictly smaller pieces -/

/-- `u` is a proper subtree of `t`. -/
def subT (u : Tree) : Tree → Bool
  | .leaf => false
  | .stem t => u == t || subT u t
  | .fork a b => u == a || u == b || subT u a || subT u b

theorem subT_size {u : Tree} : ∀ {t : Tree}, subT u t = true → size u < size t
  | .leaf, h => by simp [subT] at h
  | .stem t, h => by
    simp only [subT, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · simp [size]
    · have := subT_size h; simp [size]; omega
  | .fork a b, h => by
    simp only [subT, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | h) | h
    · simp only [size]; omega
    · simp only [size]; omega
    · have := subT_size h; simp only [size]; omega
    · have := subT_size h; simp only [size]; omega

/-- `x` is a proper piece of `v`: a child, or a piece of a child, read off the
value's known structure. -/
def subV (x : Val) : Val → Bool
  | .known t => match x with
    | .known u => subT u t
    | _ => false
  | .hstem a => x == a || subV x a
  | .hfork a b => x == a || x == b || subV x a || subV x b
  | .sym _ _ => false
  | .app _ _ => false
  | .nk _ => false

/-- **A piece is smaller** in every instance. -/
theorem subV_size {σ φ} {x : Val} : ∀ {v : Val}, subV x v = true → size (inst σ φ x) < size (inst σ φ v)
  | .known t, h => by
    cases x with
    | known u => exact subT_size h
    | _ => simp [subV] at h
  | .hstem a, h => by
    simp only [subV, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · simp only [inst, size]; omega
    · have := subV_size (σ := σ) (φ := φ) h; simp only [inst, size]; omega
  | .hfork a b, h => by
    simp only [subV, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | h) | h
    · simp only [inst, size]; omega
    · simp only [inst, size]; omega
    · have := subV_size (σ := σ) (φ := φ) (v := a) h; simp only [inst, size]; omega
    · have := subV_size (σ := σ) (φ := φ) (v := b) h; simp only [inst, size]; omega
  | .sym _ _, h => by simp [subV] at h
  | .app _ _, h => by simp [subV] at h
  | .nk _, h => by simp [subV] at h

/-! ## Searching by input -/

/-- The first symbol of a value with a split table. -/
def firstSplit : Val → Option SymId
  | .known _ => none
  | .sym c n => if c.splits then some (c, n) else none
  | .hstem a => firstSplit a
  | .hfork a b => match firstSplit a with
    | some s => some s
    | none => firstSplit b
  | .app f a => match firstSplit f with
    | some s => some s
    | none => firstSplit a
  | .nk f => firstSplit f

/-- Split `s` by its table, with names from `k`, and search each alternative. -/
def splitOn (rec : Val → Verdict) (k : Nat) (s : SymId) (inp : Val) : Verdict :=
  match s.1.table k with
  | some alts => combine (alts.map fun alt => rec (substV s alt inp))
  | none => .open_ (.opaque (.sym s.1 s.2))

/-- **The search by input** (the confirmer's `search_r`): run the claim's
machine `mk inp` from the start; at `Done v` judge `v` against the input (`ok`);
at `Need s`, with `s` a symbol of the input, split `s` and re-run each branch;
after a rejection on a symbolic input, split the input's first splittable
symbol; on a ground input, re-check concretely (`gref`) and refute with a
member. Fresh names come from the start state. -/
def inSearch (mk : Val → SMachine) (ok : Val → Val → Bool) (gref : Tree → Bool) (dom : Code)
    (fuel : Nat) : Nat → Val → Verdict
  | 0, _ => .open_ .depth
  | d + 1, inp =>
    match smRun fuel (mk inp) with
    | ⟨.live (.done v), _, calls⟩ =>
      if ok inp v then .proved calls.isEmpty
      else
        match inp with
        | .known t => if gref t && dom.memB t then .refuted t else .open_ (.rejected v)
        | _ =>
          match firstSplit inp with
          | some s => splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp
          | none => .open_ (.rejected v)
    | ⟨.need s _, _, _⟩ =>
      if s ∈ inp.syms then splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp
      else .open_ (.opaque (.sym s.1 s.2))
    | ⟨.stuck w _, _, _⟩ => .open_ w
    | ⟨.live _, _, _⟩ => .open_ .fuel

/-- What the search asks of the claim's start state, for inputs with the
invariant `G`: substituting a split symbol of the input in the state is, in
every instance, substituting it in the input; a split keeps the invariant; the
state holds the input's symbols; it adds no neutral. -/
structure MkOK (mk : Val → SMachine) (G : Val → Prop) : Prop where
  subst : ∀ s alt inp, G inp → s.1.splits = true → s ∈ inp.syms →
    ∀ σ φ, instM σ φ (substM s alt (mk inp)) = instM σ φ (mk (substV s alt inp))
  keep : ∀ s alt inp alts, G inp → s.1.table (freshK (mk inp)) = some alts → alt ∈ alts →
    G (substV s alt inp)
  syms : ∀ inp, ∀ s ∈ inp.syms, s ∈ (mk inp).syms
  nbs : ∀ inp, inp.nbs = [] → (mk inp).nbs = []

theorem table_splits {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts) :
    c.splits = true := by
  cases c <;> simp_all [Code.table, Code.splits]

theorem freshK_pos (m : SMachine) : 0 < freshK m := Nat.succ_pos _

theorem splitOn_proved {rec : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {b : Bool}
    (h : splitOn rec k s inp = .proved b) :
    ∃ alts, s.1.table k = some alts ∧ ∀ alt ∈ alts, ∃ b', rec (substV s alt inp) = .proved b' := by
  unfold splitOn at h
  split at h
  · next alts ht =>
    refine ⟨alts, ht, fun alt ha => ?_⟩
    obtain ⟨b', e, _⟩ := combine_proved h _ (List.mem_map_of_mem ha)
    exact ⟨b', e⟩
  · simp at h

theorem splitOn_refuted {rec : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {t : Tree}
    (h : splitOn rec k s inp = .refuted t) : ∃ alt, rec (substV s alt inp) = .refuted t := by
  unfold splitOn at h
  split at h
  · obtain ⟨alt, _, e⟩ := List.mem_map.1 (combine_refuted h)
    exact ⟨alt, e⟩
  · simp at h

theorem nbs_nil_subst {s : SymId} {alt v : Val} (halt : alt.nbs = []) (hv : v.nbs = []) :
    (substV s alt v).nbs = [] := by
  rcases e : (substV s alt v).nbs with _ | ⟨p, ps⟩
  · rfl
  · obtain ⟨q, hq, _⟩ := nbs_substV halt v p (by rw [e]; exact List.mem_cons_self ..)
    rw [hv] at hq; cases hq

/-- A branch of a split stands for the original: every typed filling of the
original is matched by a typed filling of one alternative that agrees on the
token and has the same instances of the start state and the input. -/
theorem branch_of {mk : Val → SMachine} {G : Val → Prop} (hmk : MkOK mk G) {tok : SymId}
    (htok : tok.1.splits = false) (htok0 : tok.2 = 0) {σ φ} (hσ : Typed σ) {s : SymId} {inp : Val}
    {alts : List Val} (hG : G inp) (hsi : s ∈ inp.syms) (ht : s.1.table (freshK (mk inp)) = some alts) :
    ∃ alt ∈ alts, ∃ σ', Typed σ' ∧ σ' tok.1 tok.2 = σ tok.1 tok.2 ∧
      instM σ' φ (mk (substV s alt inp)) = instM σ φ (mk inp) ∧
      inst σ' φ (substV s alt inp) = inst σ φ inp := by
  obtain ⟨alt, ha, σ', hb⟩ := split_cover hσ ht (φ := φ)
  have hs := table_splits ht
  refine ⟨alt, ha, σ', hb.1, ?_, ?_, ?_⟩
  · refine hb.2.2 tok.1 tok.2 (fun e => ?_) (by rw [htok0]; exact freshK_pos _)
    rw [← e] at hs; rw [hs] at htok; cases htok
  · rw [← hmk.subst _ _ _ hG hs hsi]
    exact split_inst (fresh_freshK _) hb
  · exact inst_branch (fun s' hs' => fresh_freshK _ s' (hmk.syms inp s' hs')) hb

theorem firstSplit_spec : ∀ {v : Val} {s : SymId}, firstSplit v = some s → s ∈ v.syms ∧ s.1.splits = true
  | .known _, _, h => by simp [firstSplit] at h
  | .sym c n, s, h => by
    simp only [firstSplit] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨by simp [Val.syms], ‹_›⟩
    · simp at h
  | .hstem a, s, h => by simpa [Val.syms] using firstSplit_spec (v := a) h
  | .hfork a b, s, h => by
    simp only [firstSplit] at h
    split at h
    · rename_i s' e
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨h1, h2⟩ := firstSplit_spec e
      exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := firstSplit_spec h
      exact ⟨List.mem_append_right _ h1, h2⟩
  | .app f a, s, h => by
    simp only [firstSplit] at h
    split at h
    · rename_i s' e
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨h1, h2⟩ := firstSplit_spec e
      exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := firstSplit_spec h
      exact ⟨List.mem_append_right _ h1, h2⟩
  | .nk f, s, h => by simpa [Val.syms] using firstSplit_spec (v := f) h

/-- **Proved is sound, for the search by input.** If every value the check
accepts has, for every typed filling that puts `F` at the token and disp's
answers, an instance in the relation `P` with the input's instance (given that
the start state's instance finishes there), then a proof gives `P` between the
input's instance and wherever the start state's instance finishes. -/
theorem inSearch_proved {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool}
    {dom : Code} {fuel : Nat} {G : Val → Prop} (hmk : MkOK mk G) {tok : SymId}
    (htok : tok.1.splits = false) (htok0 : tok.2 = 0) {F : Tree} {P : Tree → Tree → Prop}
    (hok : ∀ inp v, ok inp v = true → ∀ σ φ, Typed σ → σ tok.1 tok.2 = F → Truthful φ →
      AnsweredV σ φ v → (∃ N, mSettle (mAdvance (instM σ φ (mk inp)) N) = .done (inst σ φ v)) →
      P (inst σ φ inp) (inst σ φ v)) :
    ∀ (d : Nat) (inp : Val) (b : Bool), G inp → inp.nbs = [] →
    inSearch mk ok gref dom fuel d inp = .proved b →
    ∀ σ φ, Typed σ → σ tok.1 tok.2 = F → Truthful φ →
    ∀ N R, mSettle (mAdvance (instM σ φ (mk inp)) N) = .done R → P (inst σ φ inp) R
  | 0, _, _, _, _, h => by simp [inSearch] at h
  | d + 1, inp, b, hG, hinp, h => by
    intro σ φ hσ hF hT N R hN
    -- a split: each typed instance is an instance of a branch
    have hsplit : ∀ s b', s ∈ inp.syms →
        splitOn (inSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp = .proved b' →
        P (inst σ φ inp) R := by
      intro s b' hsi hs
      obtain ⟨alts, ht, hall⟩ := splitOn_proved hs
      obtain ⟨alt, ha, σ', hσ', htok', hm, hi⟩ := branch_of hmk htok htok0 hσ (φ := φ) hG hsi ht
      obtain ⟨b'', hb''⟩ := hall alt ha
      have := inSearch_proved hmk htok htok0 hok d _ b'' (hmk.keep _ _ _ _ hG ht ha)
        (nbs_nil_subst (table_nbs ht ha) hinp) hb'' σ' φ hσ' (htok'.trans hF) hT N R (by rw [hm]; exact hN)
      rwa [hi] at this
    have hAm : Answered σ φ (mk inp) := fun p hp => by rw [hmk.nbs inp hinp] at hp; cases hp
    simp only [inSearch] at h
    split at h
    · rename_i v k calls e
      have hsim := smRun_sim fuel (mk inp)
      have hcov := smRun_cover fuel (mk inp)
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, R, hN⟩
      have hR := ((h1 hC).done_of hN).2
      simp only [instM, Outcome.machine, mAdvance_done, mSettle_done, Machine.done.injEq] at hR
      subst hR
      split at h
      · rename_i hv
        exact hok inp v hv σ φ hσ hF hT (answered_done (answered_cover hcov hAm hC)) ⟨N, hN⟩
      · split at h
        · split at h <;> simp at h
        · split at h
          · next s hs => exact hsplit _ _ (firstSplit_spec hs).1 h
          · simp at h
    · rename_i s m' k calls e
      split at h
      · next hsi => exact hsplit _ _ hsi h
      · simp at h
    · simp at h
    · simp at h

/-- **Refuted is a ground witness**: a member of the domain on which the
claim's concrete re-check `gref` fails; it is a counterexample when `gref` only
fails on genuine failures, as for `indGref` (`checkIndV_refuted`). -/
theorem inSearch_refuted {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool}
    {dom : Code} {fuel : Nat} :
    ∀ (d : Nat) (inp : Val) (t : Tree), inSearch mk ok gref dom fuel d inp = .refuted t →
    dom.Mem t ∧ gref t = true
  | 0, _, _, h => by simp [inSearch] at h
  | d + 1, inp, t, h => by
    simp only [inSearch] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · rename_i hc
            simp only [Verdict.refuted.injEq] at h; subst h
            simp only [Bool.and_eq_true] at hc
            exact ⟨Code.memB_sound hc.2, hc.1⟩
          · simp at h
        · split at h
          · obtain ⟨alt, e⟩ := splitOn_refuted h
            exact inSearch_refuted d _ t e
          · simp at h
    · split at h
      · obtain ⟨alt, e⟩ := splitOn_refuted h
        exact inSearch_refuted d _ t e
      · simp at h
    · simp at h
    · simp at h

/-! ## Induction tokens -/

/-- The induction token of a claim over `d`: the function symbol `(d → Tree, 0)`.
It is filled by the claim's own function; every function is a member of
`d → Tree`, so no typing of the function is assumed by filling it. -/
def tokS (d : Code) : SymId := (.arr d .tree, 0)

/-- The token as a value. -/
def tokV (d : Code) : Val := .sym (.arr d .tree) 0

/-- The induction hypothesis at `n`: `F` maps every member of `d` strictly
smaller than `n` (by size), wherever disp's evaluator finishes, into `c`. -/
def IH (F : Tree) (d c : Code) (n : Tree) : Prop :=
  ∀ t, size t < size n → d.Mem t → ∀ r k, EvalDisp F t r k → c.Mem r

/-- `memT` at a base code. -/
def memTB (d c : Code) (inp : Val) : Code → Val → Bool
  | .tree, _ => true
  | c', .app (.sym (.arr d' c'') n) a =>
    (d' == d && c'' == .tree && n == 0 && c' == c.base && memV d a && subV a inp) ||
      (c''.base == c' && memTB d c inp d'.base a)
  | .nat, .known t => isNatB t
  | .nat, .sym c' _ => c'.base == .nat
  | .nat, .hfork (.known .leaf) w => memTB d c inp .nat w
  | .bool, .known t => t == .leaf || t == .stem .leaf
  | .bool, .sym c' _ => c'.base == .bool
  | .arr d' c', .sym c'' _ => c'' == .arr d' c'
  | _, _ => false

/-- **Membership with the induction licence.** As `memV`, and in addition the
token's answer `tok x` is accepted at the claim's codomain `c` when `x` is
accepted at the domain `d` and is a proper piece of the input (`subV`): the
confirmer's `apply_ih`, which licenses only input pieces strictly below the
root. The token is not accepted by the arrow rule except at `Tree`. -/
def memT (d c : Code) (inp : Val) (c' : Code) (v : Val) : Bool := memTB d c inp c'.base v

theorem memTB_sound {d c : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : IH (σ (.arr d .tree) 0) d c (inst σ φ inp)) (v : Val) :
    ∀ (c' : Code), memTB d c inp c' v = true → AnsweredV σ φ v → c'.Mem (inst σ φ v) := by
  induction v with
  | known t =>
    intro c' h _
    cases c' with
    | nat => show IsNat t; exact isNatB_iff.1 (by simpa [memTB] using h)
    | bool => show t = .leaf ∨ t = .stem .leaf; simpa [memTB] using h
    | tree => trivial
    | _ => simp [memTB] at h
  | sym c'' n =>
    intro c' h _
    cases c' with
    | tree => trivial
    | nat =>
      simp only [memTB, beq_iff_eq] at h
      have := (Code.mem_base c'' _).2 (hσ c'' n); rw [h] at this; exact this
    | bool =>
      simp only [memTB, beq_iff_eq] at h
      have := (Code.mem_base c'' _).2 (hσ c'' n); rw [h] at this; exact this
    | arr _ _ => simp only [memTB, beq_iff_eq] at h; subst h; exact hσ _ n
    | quot _ _ => simp [memTB] at h
  | hstem a _ => intro c' h _; cases c' <;> simp [memTB] at h; trivial
  | hfork a w _ ihw =>
    intro c' h hA
    cases c' with
    | tree => trivial
    | nat =>
      cases a with
      | known t =>
        cases t with
        | leaf =>
          exact IsNat.succ (ihw .nat (by simpa [memTB] using h)
            (fun p hp => hA p (by simp [Val.nbs, hp])))
        | _ => simp [memTB] at h
      | _ => simp [memTB] at h
    | _ => simp [memTB] at h
  | app f a _ iha =>
    intro c' h hA
    have hAa : AnsweredV σ φ a := fun p hp => hA p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    have hE := hA _ (List.mem_cons_self ..)
    cases c' with
    | tree => trivial
    | _ =>
      cases f with
      | sym cf n =>
        cases cf with
        | arr d' c'' =>
          simp only [memTB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨⟨hd', hc''⟩, hn⟩, hc'⟩, hd⟩, hsub⟩ | ⟨hc'', hd⟩
          · subst hd' hc'' hn
            rw [hc']
            exact (Code.mem_base c _).2
              (hih _ (subV_size hsub) (memV_sound hσ a _ hd hAa) _ _ hE)
          · rw [← hc'']
            exact (Code.mem_base c'' _).2
              (hσ (.arr d' _) n _ ((Code.mem_base d' _).1 (iha d'.base hd hAa)) _ _ hE)
        | _ => simp [memTB] at h
      | _ => simp [memTB] at h
  | nk f _ => intro c' h _; cases c' <;> simp [memTB] at h; trivial

theorem memT_sound {d c : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : IH (σ (.arr d .tree) 0) d c (inst σ φ inp)) (v : Val) (c' : Code)
    (h : memT d c inp c' v = true) (hA : AnsweredV σ φ v) : c'.Mem (inst σ φ v) :=
  (Code.mem_base c' _).1 (memTB_sound hσ hih v c'.base h hA)

/-- The start of an induction claim: the step function applied to the token,
then to the input. The step is a value: a known tree, or one with symbols for
the claim's other hypotheses. -/
def indMk (stepV : Val) (d : Code) (inp : Val) : SMachine := .run stepV (tokV d) [.to inp]

/-- The inputs' invariant: none of their symbols is one of the step's. -/
def Apart (stepV inp : Val) : Prop := ∀ s ∈ inp.syms, s ∉ stepV.syms

theorem code_arr_ne (d : Code) : Code.arr d .tree ≠ d := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

theorem syms_mkStem (a : Val) : (mkStem a).syms = a.syms := by cases a <;> rfl

theorem syms_mkFork (a b : Val) : (mkFork a b).syms = a.syms ++ b.syms := by
  cases a <;> cases b <;> simp [mkFork, Val.syms]

theorem syms_substV {s : SymId} {alt : Val} {s' : SymId} :
    ∀ {v : Val}, s' ∈ (substV s alt v).syms → s' ∈ v.syms ∨ s' ∈ alt.syms
  | .known _, h => by simp [substV, Val.syms] at h
  | .sym c n, h => by
    simp only [substV] at h
    split at h
    · exact .inr h
    · exact .inl h
  | .hstem a, h => by
    rw [substV, syms_mkStem] at h
    simpa [Val.syms] using syms_substV (v := a) h
  | .hfork a b, h => by
    rw [substV, syms_mkFork, List.mem_append] at h
    simp only [Val.syms, List.mem_append]
    rcases h with h | h
    · rcases syms_substV h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases syms_substV h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | .app f a, h => by
    simp only [substV, Val.syms, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases syms_substV h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases syms_substV h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | .nk f, h => by
    simp only [substV, Val.syms] at h ⊢
    exact syms_substV h

theorem table_syms {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts) {alt : Val}
    (ha : alt ∈ alts) {s : SymId} (hs : s ∈ alt.syms) : k ≤ s.2 := by
  cases c <;> simp only [Code.table, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  · rcases ha with rfl | rfl
    · simp [Val.syms] at hs
    · simp [Val.syms] at hs; rw [hs]; exact Nat.le_refl _
  · rcases ha with rfl | rfl <;> simp [Val.syms] at hs
  · rcases ha with rfl | rfl | rfl
    · simp [Val.syms] at hs
    · simp [Val.syms] at hs; rw [hs]; exact Nat.le_refl _
    · simp [Val.syms] at hs; rcases hs with rfl | rfl <;> simp

theorem indMk_ok {stepV : Val} (hn : stepV.nbs = []) (d : Code) : MkOK (indMk stepV d) (Apart stepV) where
  subst s alt inp hG hs hsi σ φ := by
    have hne : (Code.arr d .tree, 0) ≠ s := by
      intro e; rw [← e] at hs; simp [Code.splits] at hs
    have hstep : inst σ φ (substV s alt stepV) = inst σ φ stepV := by
      rw [inst_subst]
      refine inst_congr stepV fun s' hs' => ?_
      have : (s'.1, s'.2) ≠ s := fun e => hG s hsi (by rw [← e]; exact hs')
      exact upd_other this
    simp [indMk, substM, instM, tokV, substV, substF, instSt, instF, hne, hstep]
  keep s alt inp alts hG ht ha s' hs' := by
    rcases syms_substV hs' with h | h
    · exact hG s' h
    · intro hst
      have h1 := table_syms ht ha h
      have h2 := fresh_freshK (indMk stepV d inp) s'
        (by simp only [indMk, SMachine.syms, List.mem_append]; exact .inl (.inl hst))
      omega
  syms inp s hs := by simp [indMk, SMachine.syms, stSyms, SFrame.syms, hs]
  nbs inp h := by simp [indMk, tokV, SMachine.nbs, SMachine.vals, stVals, SFrame.vals, Val.nbs, h, hn]

/-- A sound test of non-membership: `true` only for a tree that is not a
member. It is complete at `Nat`, `Bool` and `Tree` (and at quotients of them);
at an arrow it never answers `true`, since a known function's membership is
not decided by inspecting it. -/
def Code.notMemB : Code → Tree → Bool
  | .nat, t => !isNatB t
  | .bool, t => !(t == .leaf || t == .stem .leaf)
  | .tree, _ => false
  | .arr _ _, _ => false
  | .quot b _, t => b.notMemB t

theorem Code.notMemB_sound {c : Code} {t : Tree} (h : c.notMemB t = true) : ¬ c.Mem t := by
  induction c with
  | nat =>
    intro hm
    simp only [Code.notMemB, Bool.not_eq_true'] at h
    rw [isNatB_iff.2 hm] at h; cases h
  | bool =>
    intro hm
    simp only [Code.notMemB, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases hm with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  | tree => simp [Code.notMemB] at h
  | arr _ _ => simp [Code.notMemB] at h
  | quot b _ ih => exact ih h

/-- The concrete re-check of an induction claim on a ground input: run the
claim's function and reject an answer that is not a member of the codomain
(`Code.notMemB`; at an arrow codomain nothing is rejected). -/
def indGref (F : Tree) (c : Code) (fuel : Nat) (t : Tree) : Bool :=
  match runDisp fuel F t with
  | some (r, _) => c.notMemB r
  | none => false

/-- **An induction claim** with a step given as a value: "the fixed point of
the step maps every member of `d` into `c`", searched from the step applied to
the token and an input symbol. `F` is the concrete function used to re-check
ground inputs. -/
def checkIndV (d c : Code) (stepV : Val) (F : Tree) (fuel depth : Nat) : Verdict :=
  inSearch (indMk stepV d) (fun inp v => memT d c inp c v) (indGref F c fuel) d fuel depth (.sym d 0)

/-- An induction claim for a known step. -/
def checkInd (d c : Code) (step F : Tree) (fuel depth : Nat) : Verdict :=
  checkIndV d c (.known step) F fuel depth

/-- **A proved induction claim holds, by well-founded induction on the input.**
For every typed filling `σ0` of the step's own symbols and every function `F'`
that unfolds the step's instance, every member `n` of `d`: wherever disp's
evaluator finishes `F' n`, the answer is a member of `c`. The step must hold no
neutral, nor the input symbol or the token. -/
theorem checkIndV_sound {d c : Code} {stepV : Val} {F : Tree} {fuel depth : Nat} {b : Bool}
    (h : checkIndV d c stepV F fuel depth = .proved b) (hn : stepV.nbs = [])
    (hd : (d, 0) ∉ stepV.syms) (htk : tokS d ∉ stepV.syms) {σ0 : Code → Nat → Tree} (hσ0 : Typed σ0)
    {F' : Tree} (hF : Unfolds (inst σ0 dispAns stepV) F') :
    ∀ n, d.Mem n → ∀ r k, EvalDisp F' n r k → c.Mem r := by
  intro n
  induction hs : size n using Nat.strongRecOn generalizing n with
  | _ s ih =>
    intro hn' r k hE
    obtain ⟨G, k1, k2, h1, h2⟩ := hF n r k hE
    let σ := upd (upd σ0 (d, 0) n) (tokS d) F'
    have hσ : Typed σ := typed_upd (typed_upd hσ0 hn') (fun _ _ _ _ _ => trivial)
    have hσF : σ (tokS d).1 (tokS d).2 = F' := upd_same _ _ _
    have hne : (d, 0) ≠ tokS d := fun e => code_arr_ne d (congrArg Prod.fst e).symm
    have hσn : σ d 0 = n := by
      show upd (upd σ0 (d, 0) n) (tokS d) F' d 0 = n
      rw [upd_other hne]; exact upd_same _ _ _
    have hstep : inst σ dispAns stepV = inst σ0 dispAns stepV := by
      refine inst_congr stepV fun s' hs' => ?_
      have e1 : (s'.1, s'.2) ≠ tokS d := fun e => htk (by rw [← e]; exact hs')
      have e2 : (s'.1, s'.2) ≠ (d, 0) := fun e => hd (by rw [← e]; exact hs')
      show upd (upd σ0 (d, 0) n) (tokS d) F' s'.1 s'.2 = _
      rw [upd_other e1, upd_other e2]
    have hinst : instM σ dispAns (indMk stepV d (.sym d 0)) =
        .run (inst σ0 dispAns stepV) F' [.to n] := by
      simp only [indMk, instM, inst, instSt, List.map, instF, tokV, hσn, hstep]
      rw [show σ (.arr d .tree) 0 = F' from hσF]
    have hN : mSettle (mAdvance (instM σ dispAns (indMk stepV d (.sym d 0))) (k1 + k2)) = .done r := by
      rw [hinst]
      exact ((h1.reach [.to n]).trans (h2.reach [])).1
    have hap : Apart stepV (.sym d 0) := fun s' hs' => by
      simp only [Val.syms, List.mem_singleton] at hs'; subst hs'; exact hd
    have := inSearch_proved (indMk_ok hn d) (tok := tokS d) rfl rfl (F := F')
      (P := fun n R => IH F' d c n → c.Mem R)
      (fun inp v hv σ φ hσ hF hT hA _ hih => memT_sound hσ (by rw [← hF] at hih; exact hih) v c hv hA)
      depth (.sym d 0) b hap rfl h σ dispAns hσ hσF dispAns_truthful _ r hN
    simp only [inst, hσn] at this
    exact this fun t ht ht' r' k' hE' => ih (size t) (hs ▸ ht) t rfl ht' r' k' hE'

/-- **A proved induction claim holds**, for a known step: for every function
`F'` that unfolds `step` (`fixD step` does, `fixD_unfolds`), every member `n`
of `d`, wherever disp's evaluator finishes `F' n`, the answer is a member of
`c`. -/
theorem checkInd_sound {d c : Code} {step F : Tree} {fuel depth : Nat} {b : Bool}
    (h : checkInd d c step F fuel depth = .proved b) {F' : Tree} (hF : Unfolds step F') :
    ∀ n, d.Mem n → ∀ r k, EvalDisp F' n r k → c.Mem r :=
  checkIndV_sound h rfl (by simp [Val.syms]) (by simp [Val.syms]) (σ0 := fun c _ => c.dflt)
    (fun c _ => Code.mem_dflt c) hF

/-- **A refuted induction claim has a genuine counterexample**, re-run on
disp's evaluator: a member of the domain on which `F` answers a tree outside
the codomain. -/
theorem checkIndV_refuted {d c : Code} {stepV : Val} {F : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkIndV d c stepV F fuel depth = .refuted t) :
    d.Mem t ∧ ∃ r k, EvalDisp F t r k ∧ ¬ c.Mem r := by
  obtain ⟨hm, hg⟩ := inSearch_refuted depth _ t h
  refine ⟨hm, ?_⟩
  unfold indGref at hg
  split at hg
  · rename_i r k e
    exact ⟨r, k, runDisp_sound _ _ _ _ _ e, Code.notMemB_sound hg⟩
  · simp at hg

/-! ## Fuel: a run stops for lack of fuel only on costly instances -/

theorem ofBlk_not_live (b : Blk) (m m' : SMachine) : Outcome.ofBlk b m ≠ .live m' := by
  cases b <;> simp [Outcome.ofBlk]

/-- A live dispatch on a settled head counts a dispatch or makes a call. -/
theorem sDispatchR_progress {f x : Val} {st : List SFrame} {m' : SMachine}
    (h : (sDispatchR f x st).out = .live m') (hf : ∀ a, view f ≠ some .leaf ∧ view f ≠ some (.stem a)) :
    1 ≤ (sDispatchR f x st).steps + (sDispatchR f x st).calls.length := by
  revert h
  unfold sDispatchR
  split
  · split
    · intro _; simp
    · intro h; exact absurd h (ofBlk_not_live _ _ _)
  · split
    · intro h; exact absurd h (ofBlk_not_live _ _ _)
    · intro _; simp
    · split
      · intro _; simp
      · intro _; simp
      · split
        · intro _; simp
        · intro h; exact absurd h (ofBlk_not_live _ _ _)
    · split
      · intro _; simp
      · intro _; simp
      · intro _; simp
      · split
        · intro _; simp
        · intro h; exact absurd h (ofBlk_not_live _ _ _)
  · next sh hnf hv =>
    intro _
    cases sh with
    | leaf => exact absurd hv (hf (.known .leaf)).1
    | stem a => exact absurd hv (hf a).2
    | fork a b => exact absurd rfl (hnf a b)

/-- The dispatch, with the normalizer clause, counts a dispatch or makes a
call. -/
theorem sDispatch_progress {f x : Val} {st : List SFrame} {m' : SMachine}
    (h : (sDispatch f x st).out = .live m') (hf : ∀ a, view f ≠ some .leaf ∧ view f ≠ some (.stem a)) :
    1 ≤ (sDispatch f x st).steps + (sDispatch f x st).calls.length := by
  unfold sDispatch at h ⊢
  split
  · simp
  · rename_i hc
    simp only [hc] at h
    exact sDispatchR_progress h hf

/-- **A live step makes progress**: it finishes, counts a dispatch, or makes a
call. -/
theorem smStep_progress {m m' : SMachine} (h : (smStep m).out = .live m') :
    (∃ v, m' = .done v) ∨ 1 ≤ (smStep m).steps + (smStep m).calls.length := by
  have hset : ∀ m'', (sSettle m).1 = .live m'' → m''.Settled := fun _ h => sSettle_settled m h
  unfold smStep at h ⊢
  split at h
  · rename_i f x st cs e
    right
    have hs := hset (.run f x st) (by rw [e])
    simp only [List.length_append]
    have := sDispatch_progress h hs
    omega
  · rename_i o cs hne e
    simp only at h
    subst h
    have hs := hset m' (by rw [e])
    cases m' with
    | done v => exact .inl ⟨v, rfl⟩
    | run f x st => exact (hne f x st rfl).elim
    | ret v st => exact absurd hs id

/-- **A run that stops for lack of fuel took a step for each unit of fuel**:
each live step counted a dispatch or made a call. -/
theorem smRun_fuel_steps : ∀ (n : Nat) (m m' : SMachine), (smRun n m).out = .live m' → (∀ v, m' ≠ .done v) →
    n ≤ (smRun n m).steps + (smRun n m).calls.length
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, .done v, m', h, hm' => by
    simp only [smRun, Outcome.live.injEq] at h
    exact absurd h.symm (hm' v)
  | n + 1, .run f x st, m', h, hm' => by
    simp only [smRun] at h ⊢
    split at h
    · rename_i m1 e
      simp only at h ⊢
      have ih := smRun_fuel_steps n m1 m' h hm'
      rcases smStep_progress e with ⟨v, rfl⟩ | hp
      · cases n with
        | zero => simp only [smRun, Outcome.live.injEq] at h; exact absurd h.symm (hm' v)
        | succ n => simp only [smRun, Outcome.live.injEq] at h; exact absurd h.symm (hm' v)
      · simp only [List.length_append]; omega
    · rename_i o ho
      simp only at h
      exact absurd h (ho _)
  | n + 1, .ret v st, m', h, hm' => by
    simp only [smRun] at h ⊢
    split at h
    · rename_i m1 e
      simp only at h ⊢
      have ih := smRun_fuel_steps n m1 m' h hm'
      rcases smStep_progress e with ⟨v, rfl⟩ | hp
      · cases n with
        | zero => simp only [smRun, Outcome.live.injEq] at h; exact absurd h.symm (hm' v)
        | succ n => simp only [smRun, Outcome.live.injEq] at h; exact absurd h.symm (hm' v)
      · simp only [List.length_append]; omega
    · rename_i o ho
      simp only at h
      exact absurd h (ho _)

theorem charges_ge {σ φ} : ∀ (cs : List SCall), (∀ c ∈ cs, 1 ≤ charge σ φ c) → cs.length ≤ charges σ φ cs
  | [], _ => Nat.zero_le _
  | c :: cs, h => by
    have := charges_ge cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have hc := h c (List.mem_cons_self ..)
    have e : charges σ φ (c :: cs) = charge σ φ c + charges σ φ cs := by simp [charges]
    rw [e, List.length_cons]
    omega

/-- A dispatch on a fork head counts at least one. -/
theorem EvalDisp.fork_pos {a b z r : Tree} {n : Nat} (h : EvalDisp (.fork a b) z r n) : 1 ≤ n := by
  cases h <;> omega

/-- A call of a fork that is not written `△ △ w` is charged at least one
dispatch. -/
theorem charge_pos {σ φ} {c : SCall} (hA : Answers σ φ [c]) (hk : isKLit (c.F σ φ) = false)
    (hf : ∃ a b, c.F σ φ = .fork a b) : 1 ≤ charge σ φ c := by
  have h := answers_single.1 hA
  obtain ⟨a, b, e⟩ := hf
  have hpos : 1 ≤ (φ (c.F σ φ) (c.X σ φ)).2 := by
    rw [e] at h ⊢
    exact EvalDisp.fork_pos h
  unfold charge
  split <;> simp [kc, hk] <;> omega

/-- **Fuel is enough once some instance is cheaper.** If a run stops for lack
of fuel, then every instance whose calls are answered, and charged at least
one dispatch each, has not finished after fewer dispatches than the fuel: so a
fuel above the count of one instance never ends a run for lack of fuel. -/
theorem smRun_fuel_count {n : Nat} {m m' : SMachine} (h : (smRun n m).out = .live m')
    (hm' : ∀ v, m' ≠ .done v) {σ φ} (hA : Answers σ φ (smRun n m).calls)
    (hc : ∀ c ∈ (smRun n m).calls, 1 ≤ charge σ φ c) {N : Nat} {R : Tree}
    (hN : mSettle (mAdvance (instM σ φ m) N) = .done R) : n ≤ N := by
  have h1 := smRun_fuel_steps n m m' h hm'
  have h2 := ((smRun_sound n m hA).done_of hN).1
  have h3 := charges_ge _ hc
  omega

/-! ## Examples: recursion through the token -/

/-- `λx. succ (succ x)`, compiled by `Expr.lam`. -/
def succ2 : Tree := lam ρ0 (.app (.const (.stem .leaf)) (.app (.const (.stem .leaf)) (.var none)))

/-- The step of `F 0 = z`, `F (n + 1) = s (F n)`: `λself. △ (△ z △) (K (S (K s) self))`,
a triage whose successor branch applies `s` to `self n'`; the recursive call is
the second branch of an S step, where a function symbol is called. -/
def natRecStep (z s : Tree) : Tree :=
  lam ρ0 (bF (.const (.fork z .leaf)) (bF (.const .leaf) (bF (bS (.const (.fork .leaf s))) (.var none))))

/-- Doubling: `dbl 0 = 0`, `dbl (n + 1) = succ (succ (dbl n))`. -/
def dblStep : Tree := natRecStep .leaf succ2

/-- The identity by recursion: `F 0 = 0`, `F (n + 1) = succ (F n)`. -/
def idRStep : Tree := natRecStep .leaf (.stem .leaf)

/-- A wrong base: `F 0 = △ △`, not a natural. -/
def badBaseStep : Tree := natRecStep (.stem .leaf) succ2

/-- A recursive call on a larger input: `F 0 = 0`, `F (n + 1) = F (n + 3)`. -/
def upStep : Tree :=
  lam ρ0 (bF (.const (.fork .leaf .leaf)) (bF (.const .leaf)
    (bF (bS (bF (.const .leaf) (bF (bS (.const (.fork .leaf idL))) (.var none)))) (.const succ2))))

/-- The symbolic runs of doubling: on the input symbol it needs the symbol
after eight dispatches; on `zero` it answers `zero` after nine; on `succ n'` it answers
`succ (succ (tok n'))` after fourteen, with one call of the token on the piece
`n'`. -/
theorem dbl_runs :
    smRun 50 (indMk (.known dblStep) .nat (.known .leaf)) = ⟨.live (.done (.known .leaf)), 9, []⟩ ∧
    smRun 50 (indMk (.known dblStep) .nat (.hfork (.known .leaf) (.sym .nat 1))) =
      ⟨.live (.done (.hfork (.known .leaf) (.hfork (.known .leaf) (.app (tokV .nat) (.sym .nat 1))))), 14,
        [⟨tokV .nat, .sym .nat 1, true⟩]⟩ := by
  decide

set_option maxRecDepth 100000 in
/-- **Recursion through the token is proved; a wrong base is refuted; calls on
pieces that are not smaller stay `Open`.** Doubling and the identity by
recursion map naturals to naturals (one split, the successor branch licensed by
the token on the predecessor); doubling does not map naturals to booleans
(`dbl 1 = 2`) nor trees to naturals (on `△ △`); a base `△ △` is refuted on
`zero`. The step `λself. self` (whose fixed point never finishes) and the call
`F (n + 1) = F (n + 3)` are not licensed and stay `Open`. -/
theorem induction_examples :
    checkInd .nat .nat dblStep (fixD dblStep) 50 3 = .proved false ∧
    checkInd .nat .nat idRStep (fixD idRStep) 50 3 = .proved false ∧
    checkInd .nat .bool dblStep (fixD dblStep) 300 3 = .refuted (.fork .leaf .leaf) ∧
    checkInd .tree .nat dblStep (fixD dblStep) 300 3 = .refuted (.stem .leaf) ∧
    checkInd .nat .nat badBaseStep (fixD badBaseStep) 300 3 = .refuted .leaf ∧
    checkInd .nat .nat idL (fixD idL) 300 3 = .open_ (.rejected (.app (tokV .nat) (.known .leaf))) ∧
    (checkInd .nat .nat upStep (fixD upStep) 300 4 matches .open_ (.rejected _)) := by
  decide

/-- So doubling, as disp's evaluator runs its fixed point, maps every natural
on which it finishes to a natural. -/
theorem dbl_nat {n r : Tree} {k : Nat} (hn : IsNat n) (h : EvalDisp (fixD dblStep) n r k) : IsNat r :=
  checkInd_sound induction_examples.1 (fixD_unfolds dblStep) n hn r k h

/-- And it is not a map into the booleans: on `1` it answers `2`. -/
theorem dbl_not_bool : ∃ r k, EvalDisp (fixD dblStep) (.fork .leaf .leaf) r k ∧ ¬ Code.Mem .bool r :=
  (checkIndV_refuted induction_examples.2.2.1).2

/-- The step `λself. K 0`: its fixed point answers the constant function
`K 0`, a member of `Nat → Nat`, on every input. -/
def constStep : Tree := .fork .leaf (.fork .leaf (.fork .leaf .leaf))

/-- **No refutation at an arrow codomain.** The fixed point of `λself. K 0`
maps every natural to `K 0`, a member of `Nat → Nat`. The check does not
recognise a known function as a member, so the claim stays `Open`; the ground
re-check never rejects at an arrow, so it is not refuted (before the fix it
was refuted on `zero`). -/
theorem const_arrow_open :
    (checkInd .nat (.arr .nat .nat) constStep (fixD constStep) 100 3 matches .open_ _) = true := by
  decide

set_option maxRecDepth 100000 in
/-- **Without the token the split tree does not close.** Running the fixed
point itself on a symbol (`SymSearch.checkClaim`), each unfolding needs the
symbol the previous split left: at depths 3 and 6 the search ends for lack of
depth. -/
theorem dbl_without_token :
    checkClaim natV 300 3 (fixD dblStep) .nat = .open_ .depth ∧
    checkClaim natV 300 6 (fixD dblStep) .nat = .open_ .depth := by
  decide

/-! ## A class: every `nat_rec`, by one finite search -/

/-- `Expr.lam` over partly-known values: the closure of an abstraction whose
outer variables are values, built canonically. -/
def lamV {V : Type} (ρ : V → Val) : Expr (Option V) → Val
  | .var none => .known idL
  | .var (some x) => mkFork (.known .leaf) (ρ x)
  | .const a => .known (.fork .leaf a)
  | .app p q => mkFork (mkStem (lamV ρ p)) (lamV ρ q)

theorem inst_lamV {V : Type} {σ φ} (ρ : V → Val) :
    ∀ e : Expr (Option V), inst σ φ (lamV ρ e) = lam (fun x => inst σ φ (ρ x)) e
  | .var none => rfl
  | .var (some x) => by simp [lamV, inst_mkFork, inst, lam]
  | .const a => rfl
  | .app p q => by simp [lamV, inst_mkFork, inst_mkStem, lam, inst_lamV ρ p, inst_lamV ρ q]

theorem lamV_nbs {V : Type} (ρ : V → Val) (hρ : ∀ x, (ρ x).nbs = []) :
    ∀ e : Expr (Option V), (lamV ρ e).nbs = []
  | .var none => rfl
  | .var (some x) => by simp [lamV, nbs_mkFork, Val.nbs, hρ]
  | .const a => rfl
  | .app p q => by simp [lamV, nbs_mkFork, nbs_mkStem, lamV_nbs ρ hρ p, lamV_nbs ρ hρ q]

theorem lamV_syms {V : Type} (ρ : V → Val) {s : SymId} :
    ∀ e : Expr (Option V), s ∈ (lamV ρ e).syms → ∃ x, s ∈ (ρ x).syms
  | .var none, h => by simp [lamV, Val.syms] at h
  | .var (some x), h => by
    simp only [lamV, syms_mkFork, Val.syms, List.nil_append] at h; exact ⟨x, h⟩
  | .const a, h => by simp [lamV, Val.syms] at h
  | .app p q, h => by
    simp only [lamV, syms_mkFork, syms_mkStem, List.mem_append] at h
    rcases h with h | h
    · exact lamV_syms ρ p h
    · exact lamV_syms ρ q h

/-- The step of `nat_rec z s`, with `z` and `s` as variables (`true`, `false`):
`λself. △ (△ z △) (K (S (K Q) self))`, `Q = S (K I) s`, so that the successor
branch calls `self` on the predecessor as the second branch of an S step, and
then calls `s` on its answer as the second branch of another. -/
def recBody : Expr (Option Bool) :=
  bF (bF (.var (some true)) (.const .leaf))
    (bF (.const .leaf) (bF (bS (bF (.const .leaf) (bF (bS (.const (.fork .leaf idL))) (.var (some false)))))
      (.var none)))

/-- `nat_rec z s`'s step: `F 0 = z`, `F (n + 1) = s (F n)`. -/
def natRecH (z s : Tree) : Tree := lam (fun b => if b then z else s) recBody

/-- The same step with `z` a symbol of `c` and `s` a symbol of `c → c`. -/
def natRecV (c : Code) : Val := lamV (fun b => if b then .sym c 1 else .sym (.arr c c) 1) recBody

/-- **One finite search proves every `nat_rec`.** With `z` and `s` as
hypotheses, the induction search on the step closes after one split, at the
codes `Nat`, `Bool` and `Tree`: the zero branch answers `z`, the successor
branch `s (tok n')`, accepted by the arrow rule on the token's licensed
answer. -/
theorem natRec_search :
    checkIndV .nat .nat (natRecV .nat) .leaf 40 2 = .proved false ∧
    checkIndV .nat .bool (natRecV .bool) .leaf 40 2 = .proved false ∧
    checkIndV .nat .tree (natRecV .tree) .leaf 40 2 = .proved false := by
  decide

theorem natRecV_inst {c : Code} {z s : Tree} :
    inst (upd (upd (fun c' _ => c'.dflt) (c, 1) z) (.arr c c, 1) s) dispAns (natRecV c) = natRecH z s := by
  rw [natRecV, inst_lamV, natRecH]
  congr 1
  funext b
  cases b
  · simp [inst, upd]
  · have : (c, 1) ≠ (Code.arr c c, 1) := fun e => by
      have := congrArg (fun p => sizeOf p.1) e; simp at this <;> omega
    simp [inst, upd, this]

/-- **The class, proved**: for every member `z` of `c` and every `s` in
`c → c` (partially correct), the fixed point of `nat_rec z s` maps every
natural, wherever disp's evaluator finishes, into `c`; for `c` = `Nat`,
`Bool`, `Tree`. -/
theorem natRec_sound {c : Code} (hc : c = .nat ∨ c = .bool ∨ c = .tree) {z s : Tree} (hz : c.Mem z)
    (hs : Code.Mem (.arr c c) s) : ∀ n, IsNat n → ∀ r k, EvalDisp (fixD (natRecH z s)) n r k → c.Mem r := by
  have hsearch : checkIndV .nat c (natRecV c) .leaf 40 2 = .proved false := by
    rcases hc with rfl | rfl | rfl
    · exact natRec_search.1
    · exact natRec_search.2.1
    · exact natRec_search.2.2
  have hne : (c, 1) ≠ (Code.arr c c, 1) := fun e => by
    have := congrArg (fun p => sizeOf p.1) e; simp at this <;> omega
  have hσ : Typed (upd (upd (fun c' _ => c'.dflt) (c, 1) z) (.arr c c, 1) s) :=
    typed_upd (typed_upd (fun c _ => Code.mem_dflt c) hz) hs
  have hsyms : ∀ s' ∈ (natRecV c).syms, s' = (c, 1) ∨ s' = (.arr c c, 1) := by
    intro s' h
    obtain ⟨x, hx⟩ := lamV_syms _ recBody h
    cases x <;> simp [Val.syms] at hx <;> simp only [hx, true_or, or_true]
  refine checkIndV_sound hsearch (lamV_nbs _ (fun b => by cases b <;> rfl) _) ?_ ?_ hσ ?_
  · intro h; rcases hsyms _ h with e | e <;> simp at e
  · intro h; rcases hsyms _ h with e | e <;> simp [tokS] at e
  · rw [natRecV_inst]; exact fixD_unfolds _


end SymM
end Tree
end TreeCalculus
