/-
# N5 lane 2: an executed preflight gate before session and selection

Addresses realization review R1 findings N1–N3 with a DISTINCT program
`gfpgGate`. The frozen `gfpFormRepair` and the Refusal draft are not modified.

## Program

On `fork X N` (X = the two peer records and the request list, N = network):
1. `gfpgPreflight` runs on X BEFORE any Signal round and before selection:
   - it reads both actual allowance fields with the compiled `gfpProbe`;
   - it walks the runtime list with the compiled fixed loop `gfpLoop`;
   - each element is parsed by the compiled raw table `gfpReqParse`; a
     non-canonical element, an empty list or a `stem` list spine fails;
   - each element debits two from both counters (the first, one), and a
     counter below the requirement fails.
   It returns `fork (num m) (num n)` (pass, with the counts the session will
   leave) or a numeral (fail, never a fork).
2. An executed dispatcher on that result selects:
   - fail → the program `leaf`, so the output is `stem (fork X N)`: the
     input, byte-for-byte. Neither peer state nor the network changed, and
     the selected continuation contains no driver;
   - pass → `gfpgCore`.
3. `gfpgCore` = frozen session stage, then a double-query selection, then the
   Refusal draft's retaining stage 3 (`gfpGuardStage3`). The selection runs
   the Signal receipt checker for BOTH worlds:
   - exactly one accepts → the frozen query `gfpFRSelect` feeds the repair
     under the compiled retaining wrapper `gfpRetain`;
   - both reject (or both accept) → output `fork N tt`; no repair runs.

## Output tags (pairwise distinct)

- `stem (fork X N)`: preflight refusal; nothing advanced.
- `fork S (fork N leaf)`: repair refused; the session ran, so the peers are
  the ADVANCED post-session states (`gfp_refusal_peers_advanced`); the
  original network is retained.
- `fork S (fork N tt)`: selection rejected; peers advanced, network retained.
- `fork S (fork N' R)`: success; equal to the frozen program's output.

## Evidence

- `gfpg_preflight_funded`: exact preflight count on every funded canonical
  history (`W(first) + gfpgPreLoopW rs + 204`, with `W` the exact table count).
- `gfpg_preflight_exec` + `gfpg_pre_spec_sound` + `gfpg_preflight_pass_sound`:
  for any peer trees with numeral allowance fields and any raw list, the
  preflight passes only on a nonempty canonical list with
  `tokens ≥ 2·|rest| + 1` for both peers.
- `gfpg_gate_success_agrees`: on funded admitted inputs the gate returns
  exactly the frozen program's output.
- `gfpg_gate_repair_refused`: exact count; network retained.
- `gfpg_gate_underfunded`, `gfpg_gate_malformed`, `gfpg_gate_empty`,
  `gfpg_gate_stem_spine`: refusal with the input returned verbatim.
- N2 regression: `gfpg_frozen_stale` and `gfpg_frozen_stale_example`. With one
  token for A and two requests, the FROZEN program repairs according to B's
  FIRST request, although B's last request was never served;
  `gfpg_gate_refuses_stale` shows that the gate refuses the same input.
- N3: `gfpg_selection_separated`. A legitimate false selection
  (`leaf, tt`) runs the repair. A both-rejected readout (`leaf, leaf`)
  selects the rejection branch. The frozen selector cannot tell these apart,
  because `gfpRepairMsg false = leaf` (`gfpg_frozen_select_conflates`).

## Boundaries (not claimed)

- Peer validity (`gnpSignalPeerValid`) is NOT checked by the preflight; the
  success and repair-refusal theorems assume it, as before. The refusal
  theorems need no validity, only numeral allowance fields at the probed
  positions.
- The preflight is accounting and syntax: allowance counts and four literal
  request trees. It is not provenance, authentication or replay protection.
- Trusted current checker: the double query trusts the executed Signal
  receipt checker's answers. "Exactly one world accepted" is a consistency
  check on those answers, not evidence of origin. A state forged to pass for
  exactly one world would be accepted (compare the Forged regression for
  retraction). On canonical post-session states the rejection branch is
  unreachable (`gfpg_queries_canonical`); no concrete both-rejecting session
  trace is exhibited.
- A `stem` tail AFTER a cons cell is refused by the frozen loop's malformed
  branch (output `leaf`, a failing numeral), but no theorem here composes
  that case; only a `stem` spine at the head is proved
  (`gfpg_preflight_stem_spine`).
- Canonical triangle, precomputed table, central program, as in Realize.
- Costs: the preflight and the refusal paths are exact. The success count is
  existential (the retaining wrapper's success count is existential).
  EvalC is not physical cost.

Imports the uncompiled Refusal draft and the compiled RawSession (parser).
Second unchecked layer above compiled code; outside Refusal's closure.
UNCOMPILED.
-/
import TreeCalculus.GatFormationPushRefusal
import TreeCalculus.GatFormationPushRawSession

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Small executed pieces -/

/-- Constant `leaf`. -/
def gfpgKL : Tree := .fork .leaf .leaf

theorem gfpg_kl (z : Tree) : Tree.EvalC gfpgKL z .leaf 1 := Tree.EvalC.k .leaf z

/-- Two-step predecessor on unary numerals at least two. -/
def gfpgPred2 : Tree := .fork (.fork .leaf (.fork (.fork .leaf Tree.idT) .leaf)) .leaf

theorem gfpg_pred2 (k : Nat) : Tree.EvalC gfpgPred2 (Tree.num (k + 2)) (Tree.num k) 6 :=
  Tree.EvalC.tstem (Tree.EvalC.tstem (gtiI_run (Tree.num k)))

def gfpgDebit : Tree := gnpPairPrograms (gfbComp gfpgPred2 Tree.fstT) (gfbComp gfpgPred2 Tree.sndT)

theorem gfpg_debit (a b : Nat) :
    Tree.EvalC gfpgDebit (.fork (Tree.num (a + 2)) (Tree.num (b + 2))) (.fork (Tree.num a) (Tree.num b)) 30 :=
  (gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (Tree.num (a + 2)) (Tree.num (b + 2))) (gfpg_pred2 a))
    (r15NetCompose_cost (Tree.gcSnd (Tree.num (a + 2)) (Tree.num (b + 2))) (gfpg_pred2 b))).cast (by omega)

/-- On counters `fork a b`: both at least two → debit both by two (the
compiled Session selector); otherwise the selector's retaining branch
returns `a`, a numeral. -/
def gfpgBudget : Tree := .fork (.stem (gfpSelector gfpgDebit)) Tree.idT

theorem gfpg_budget_ok (a b : Nat) :
    Tree.EvalC gfpgBudget (.fork (Tree.num (a + 2)) (Tree.num (b + 2))) (.fork (Tree.num a) (Tree.num b)) 42 :=
  (Tree.EvalC.s (gfp_selector_yes gfpgDebit (Tree.num a) (Tree.num b))
    (gtiI_run (.fork (Tree.num (a + 2)) (Tree.num (b + 2)))) (gfpg_debit a b)).cast (by omega)

theorem gfpg_budget_sel_fail {a b : Tree} {s : Nat}
    (hs : Tree.EvalC (gfpSelector gfpgDebit) (.fork a b) Tree.fstT s) :
    Tree.EvalC gfpgBudget (.fork a b) a (s + 8) :=
  (Tree.EvalC.s hs (gtiI_run (.fork a b)) (Tree.gcFst a b)).cast (by omega)

theorem gfpg_budget_fail (x y : Nat) (h : x < 2 ∨ y < 2) :
    ∃ c, Tree.EvalC gfpgBudget (.fork (Tree.num x) (Tree.num y)) (Tree.num x) c := by
  match x, y, h with
  | 0, y, _ => exact ⟨_, gfpg_budget_sel_fail (gfp_selector_left_zero gfpgDebit (Tree.num y))⟩
  | 1, y, _ => exact ⟨_, gfpg_budget_sel_fail (gfp_selector_left_one gfpgDebit (Tree.num y))⟩
  | x + 2, 0, _ => exact ⟨_, gfpg_budget_sel_fail (gfp_selector_right_zero gfpgDebit (Tree.num x))⟩
  | x + 2, 1, _ => exact ⟨_, gfpg_budget_sel_fail (gfp_selector_right_one gfpgDebit (Tree.num x))⟩
  | x + 2, y + 2, h => exact absurd h (by omega)

/-- Dispatch on the preflight state: a numeral (failed) stays failed; a
counter pair runs the budget step. -/
def gfpgStateDisp : Tree :=
  .fork (.fork gfpgKL (.fork .leaf gfpgKL)) (.fork .leaf (.fork .leaf gfpgBudget))

def gfpgStepSt : Tree := .fork (.stem gfpgStateDisp) Tree.idT

theorem gfpg_state_disp_fork (a b : Tree) : Tree.EvalC gfpgStateDisp (.fork a b) gfpgBudget 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf gfpgBudget) a) (Tree.EvalC.k gfpgBudget b)

theorem gfpg_step_fork {a b r : Tree} {k : Nat} (h : Tree.EvalC gfpgBudget (.fork a b) r k) :
    Tree.EvalC gfpgStepSt (.fork a b) r (k + 8) :=
  (Tree.EvalC.s (gfpg_state_disp_fork a b) (gtiI_run (.fork a b)) h).cast (by omega)

theorem gfpg_step_leaf : Tree.EvalC gfpgStepSt .leaf .leaf 7 :=
  (Tree.EvalC.s (Tree.EvalC.tleaf gfpgKL (.fork .leaf gfpgKL) (.fork .leaf (.fork .leaf gfpgBudget)))
    (gtiI_run .leaf) (gfpg_kl .leaf)).cast (by omega)

theorem gfpg_step_stem (u : Tree) : Tree.EvalC gfpgStepSt (.stem u) .leaf 8 := by
  have hd : Tree.EvalC gfpgStateDisp (.stem u) gfpgKL 2 := Tree.EvalC.tstem (Tree.EvalC.k gfpgKL u)
  exact (Tree.EvalC.s hd (gtiI_run (.stem u)) (gfpg_kl (.stem u))).cast (by omega)

theorem gfpg_step_num (k : Nat) : ∃ c, Tree.EvalC gfpgStepSt (Tree.num k) .leaf c := by
  cases k with
  | zero => exact ⟨7, gfpg_step_leaf⟩
  | succ k => exact ⟨8, gfpg_step_stem (Tree.num k)⟩

/-! ## One preflight round: parse the element, then the budget step -/

def gfpgPreSel : Tree :=
  .fork (.fork gfpgKL (.fork .leaf (gfbComp gfpgStepSt Tree.fstT))) (.fork .leaf (.fork .leaf gfpgKL))

/-- Input `fork state element`. -/
def gfpgPreRound : Tree := .fork (.stem (gfbComp gfpgPreSel (gfbComp gfpReqParse Tree.sndT))) Tree.idT

theorem gfpg_pre_round_reject (st t : Tree) (hd : gfpReqDecode t = none) :
    Tree.EvalC gfpgPreRound (.fork st t) .leaf (r15NetTableW gfpReqRows t + 35) := by
  have ht := r15NetTable_evalC gfpReqRows t
  rw [gfp_req_lookup_none t hd] at ht
  have hp := r15NetCompose_cost (Tree.gcSnd st t) ht
  have hs : Tree.EvalC gfpgPreSel .leaf gfpgKL 1 :=
    Tree.EvalC.tleaf gfpgKL (.fork .leaf (gfbComp gfpgStepSt Tree.fstT)) (.fork .leaf (.fork .leaf gfpgKL))
  exact (Tree.EvalC.s (r15NetCompose_cost hp hs) (gtiI_run (.fork st t)) (gfpg_kl (.fork st t))).cast
    (by omega)

theorem gfpg_pre_round_accept {st out : Tree} {k : Nat} (a b : Bool)
    (h : Tree.EvalC gfpgStepSt st out k) :
    Tree.EvalC gfpgPreRound (.fork st (gfpReq a b)) out (r15NetTableW gfpReqRows (gfpReq a b) + k + 40) := by
  have ht := r15NetTable_evalC gfpReqRows (gfpReq a b)
  rw [gfp_req_lookup_some] at ht
  have hp := r15NetCompose_cost (Tree.gcSnd st (gfpReq a b)) ht
  have hs : Tree.EvalC gfpgPreSel (.stem (gfpReq a b)) (gfbComp gfpgStepSt Tree.fstT) 2 :=
    Tree.EvalC.tstem (Tree.EvalC.k (gfbComp gfpgStepSt Tree.fstT) (gfpReq a b))
  have hx := r15NetCompose_cost (Tree.gcFst st (gfpReq a b)) h
  exact (Tree.EvalC.s (r15NetCompose_cost hp hs) (gtiI_run (.fork st (gfpReq a b))) hx).cast (by omega)

/-! ## Native preflight semantics -/

def gfpgDebitSpec (a b : Nat) : Option (Nat × Nat) :=
  if 2 ≤ a ∧ 2 ≤ b then some (a - 2, b - 2) else none

theorem gfpg_debit_spec_cases (x y : Nat) :
    (∃ x' y', x = x' + 2 ∧ y = y' + 2 ∧ gfpgDebitSpec x y = some (x', y')) ∨
      ((x < 2 ∨ y < 2) ∧ gfpgDebitSpec x y = none) := by
  by_cases h : 2 ≤ x ∧ 2 ≤ y
  · refine Or.inl ⟨x - 2, y - 2, by omega, by omega, ?_⟩
    rw [gfpgDebitSpec, if_pos h]
  · refine Or.inr ⟨by omega, ?_⟩
    rw [gfpgDebitSpec, if_neg h]

def gfpgPreNext : Option (Nat × Nat) → Tree → Option (Nat × Nat)
  | none, _ => none
  | some (a, b), t =>
    match gfpReqDecode t with
    | none => none
    | some _ => gfpgDebitSpec a b

def gfpgPreFold : Option (Nat × Nat) → List Tree → Option (Nat × Nat)
  | o, [] => o
  | o, t :: ts => gfpgPreFold (gfpgPreNext o t) ts

/-- The whole preflight: the first element needs one token from each peer,
each later element two. -/
def gfpgPreSpec (tA tB : Nat) : List Tree → Option (Nat × Nat)
  | [] => none
  | t :: ts => gfpgPreFold (some (tA + 1, tB + 1)) (t :: ts)

/-- Tree-level state: a counter pair, or any numeral for failure. -/
def gfpgPreRel : Option (Nat × Nat) → Tree → Prop
  | none, st => ∃ k, st = Tree.num k
  | some (a, b), st => st = .fork (Tree.num a) (Tree.num b)

theorem gfpg_rel_none_iff (st : Tree) : gfpgPreRel none st ↔ ∃ k, st = Tree.num k := Iff.rfl

theorem gfpg_rel_some_iff (a b : Nat) (st : Tree) :
    gfpgPreRel (some (a, b)) st ↔ st = .fork (Tree.num a) (Tree.num b) := Iff.rfl

theorem gfpg_pre_fold_none (ts : List Tree) : gfpgPreFold none ts = none := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

theorem gfpg_pre_next_bad (o : Option (Nat × Nat)) (t : Tree) (hd : gfpReqDecode t = none) :
    gfpgPreNext o t = none := by
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    simp only [gfpgPreNext, hd]

theorem gfpg_num_ne_fork (k : Nat) (u v : Tree) : Tree.num k ≠ .fork u v := by
  intro h
  cases k with
  | zero =>
    change Tree.leaf = Tree.fork u v at h
    cases h
  | succ k =>
    change Tree.stem (Tree.num k) = Tree.fork u v at h
    cases h

theorem gfpg_decode_leaf : gfpReqDecode .leaf = none := by
  unfold gfpReqDecode
  rfl

theorem gfpg_decode_stem (u : Tree) : gfpReqDecode (.stem u) = none := by
  simp [gfpReqDecode, gfpReq]

/-! ## Executed preflight = native preflight, for every raw list -/

theorem gfpg_step_counters (x y : Nat) :
    ∃ st' c, Tree.EvalC gfpgStepSt (.fork (Tree.num x) (Tree.num y)) st' c ∧
      gfpgPreRel (gfpgDebitSpec x y) st' := by
  rcases gfpg_debit_spec_cases x y with ⟨x', y', hx, hy, hd⟩ | ⟨hlt, hd⟩
  · subst hx
    subst hy
    rw [hd]
    exact ⟨_, _, gfpg_step_fork (gfpg_budget_ok x' y'), (gfpg_rel_some_iff _ _ _).2 rfl⟩
  · rw [hd]
    obtain ⟨c, hc⟩ := gfpg_budget_fail x y hlt
    exact ⟨_, _, gfpg_step_fork hc, (gfpg_rel_none_iff _).2 ⟨x, rfl⟩⟩

theorem gfpg_pre_round_step (o : Option (Nat × Nat)) (st t : Tree) (h : gfpgPreRel o st) :
    ∃ st' c, Tree.EvalC gfpgPreRound (.fork st t) st' c ∧ gfpgPreRel (gfpgPreNext o t) st' := by
  cases hd : gfpReqDecode t with
  | none =>
    refine ⟨.leaf, _, gfpg_pre_round_reject st t hd, ?_⟩
    rw [gfpg_pre_next_bad o t hd]
    exact (gfpg_rel_none_iff _).2 ⟨0, rfl⟩
  | some r =>
    obtain ⟨a, b⟩ := r
    have ht : t = gfpReq a b := gfp_req_decode_sound t (a, b) hd
    subst ht
    cases o with
    | none =>
      obtain ⟨k, hk⟩ := (gfpg_rel_none_iff st).1 h
      subst hk
      obtain ⟨c, hc⟩ := gfpg_step_num k
      exact ⟨.leaf, _, gfpg_pre_round_accept a b hc, (gfpg_rel_none_iff _).2 ⟨0, rfl⟩⟩
    | some p =>
      obtain ⟨x, y⟩ := p
      have hst := (gfpg_rel_some_iff x y st).1 h
      subst hst
      have e : gfpgPreNext (some (x, y)) (gfpReq a b) = gfpgDebitSpec x y := by
        simp only [gfpgPreNext, gfp_req_decode_req]
      rw [e]
      obtain ⟨st', c, hc, hrel⟩ := gfpg_step_counters x y
      exact ⟨st', _, gfpg_pre_round_accept a b hc, hrel⟩

theorem gfpg_pre_session (ts : List Tree) :
    ∀ (o : Option (Nat × Nat)) (st : Tree), gfpgPreRel o st →
      ∃ f k, gfpSession gfpgPreRound st ts f k ∧ gfpgPreRel (gfpgPreFold o ts) f := by
  induction ts with
  | nil =>
    intro o st h
    exact ⟨st, 33, gfpSession.nil st, h⟩
  | cons t ts ih =>
    intro o st h
    obtain ⟨s1, c1, h1, hr1⟩ := gfpg_pre_round_step o st t h
    obtain ⟨f, k, hs, hf⟩ := ih (gfpgPreNext o t) s1 hr1
    exact ⟨f, _, gfpSession.cons h1 hs, hf⟩

/-! ## The preflight program -/

/-- Allowance fields `fork tA tB` → initial counters `fork (tA+1) (tB+1)`. -/
def gfpgPreInit : Tree := gnpPairPrograms (gfbComp .leaf Tree.fstT) (gfbComp .leaf Tree.sndT)

theorem gfpg_pre_init (tA tB : Nat) :
    Tree.EvalC gfpgPreInit (.fork (Tree.num tA) (Tree.num tB))
      (.fork (Tree.num (tA + 1)) (Tree.num (tB + 1))) 20 :=
  (gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (Tree.num tA) (Tree.num tB)) (Tree.EvalC.leaf (Tree.num tA)))
    (r15NetCompose_cost (Tree.gcSnd (Tree.num tA) (Tree.num tB)) (Tree.EvalC.leaf (Tree.num tB)))).cast
    (by omega)

/-- First element with the initial counters, then the compiled loop on the
rest. Input `fork (fork PA PB) list`. -/
def gfpgPreFirst : Tree :=
  gnpPairPrograms
    (gfbComp gfpgPreRound (gnpPairPrograms (gfbComp gfpgPreInit gfpProbe) (gfbComp Tree.fstT Tree.sndT)))
    (gfbComp Tree.sndT Tree.sndT)

def gfpgPreflight : Tree := gfbComp (gfpLoop gfpgPreRound) gfpgPreFirst

theorem gfpg_pre_first_run {X init t rest st1 f : Tree} {c0 a c1 b k : Nat}
    (h0 : Tree.EvalC (gfbComp gfpgPreInit gfpProbe) X init c0)
    (hfr : Tree.EvalC (gfbComp Tree.fstT Tree.sndT) X t a)
    (hR : Tree.EvalC gfpgPreRound (.fork init t) st1 c1)
    (hrest : Tree.EvalC (gfbComp Tree.sndT Tree.sndT) X rest b)
    (hl : Tree.EvalC (gfpLoop gfpgPreRound) (.fork st1 rest) f k) :
    Tree.EvalC gfpgPreflight X f (c0 + a + c1 + b + k + 14) :=
  (r15NetCompose_cost
    (gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec h0 hfr) hR) hrest) hl).cast (by omega)

theorem gfpg_get_first_leaf (P : Tree) :
    Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (.fork P .leaf) .leaf 9 :=
  r15NetCompose_cost (Tree.gcSnd P .leaf) gfp_fst_leaf

theorem gfpg_get_rest_leaf (P : Tree) :
    Tree.EvalC (gfbComp Tree.sndT Tree.sndT) (.fork P .leaf) .leaf 9 :=
  r15NetCompose_cost (Tree.gcSnd P .leaf) gfp_snd_leaf

theorem gfpg_get_first_cons (P t rest : Tree) :
    Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (.fork P (.fork t rest)) t 11 :=
  r15NetCompose_cost (Tree.gcSnd P (.fork t rest)) (Tree.gcFst t rest)

theorem gfpg_get_rest_cons (P t rest : Tree) :
    Tree.EvalC (gfbComp Tree.sndT Tree.sndT) (.fork P (.fork t rest)) rest 14 :=
  r15NetCompose_cost (Tree.gcSnd P (.fork t rest)) (Tree.gcSnd t rest)

theorem gfpg_fst_stem (u : Tree) : Tree.EvalC Tree.fstT (.stem u) (.stem u) 2 :=
  Tree.EvalC.tstem (Tree.EvalC.leaf u)

theorem gfpg_snd_stem (u : Tree) : Tree.EvalC Tree.sndT (.stem u) (.stem u) 2 :=
  Tree.EvalC.tstem (Tree.EvalC.leaf u)

theorem gfpg_get_first_stem (P u : Tree) :
    Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (.fork P (.stem u)) (.stem u) 10 :=
  r15NetCompose_cost (Tree.gcSnd P (.stem u)) (gfpg_fst_stem u)

theorem gfpg_get_rest_stem (P u : Tree) :
    Tree.EvalC (gfbComp Tree.sndT Tree.sndT) (.fork P (.stem u)) (.stem u) 10 :=
  r15NetCompose_cost (Tree.gcSnd P (.stem u)) (gfpg_snd_stem u)

/-- A peer record whose allowance field (at the probed position) is a numeral. -/
def gfpgTok (P : Tree) (t : Nat) : Prop := ∃ m r, P = .fork (.fork m (Tree.num t)) r

theorem gfpg_peer_tok (t : Nat) (p : gnpSignalPeer) : gfpgTok (gnpSignalPeerCode t p) t := by
  unfold gfpgTok
  exact ⟨_, _, rfl⟩

/-- For ANY peer trees with numeral allowance fields and ANY raw list of
trees, the executed preflight ends in the state the native preflight
specifies: a counter pair exactly when `gfpgPreSpec` passes, else a numeral. -/
theorem gfpg_preflight_exec (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) :
    ∃ f c, Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv ts)) f c ∧
      gfpgPreRel (gfpgPreSpec tA tB ts) f := by
  unfold gfpgTok at hA hB
  obtain ⟨mA, rA, rfl⟩ := hA
  obtain ⟨mB, rB, rfl⟩ := hB
  have hp := gfp_probe_exec mA rA mB rB (Tree.num tA) (Tree.num tB) (Tree.encEnv ts)
  have h0 := r15NetCompose_cost hp (gfpg_pre_init tA tB)
  cases ts with
  | nil =>
    have hR := gfpg_pre_round_reject (.fork (Tree.num (tA + 1)) (Tree.num (tB + 1))) .leaf gfpg_decode_leaf
    have hl := gfp_loop_exec (gfpSession.nil (R := gfpgPreRound) .leaf)
    exact ⟨.leaf, _, gfpg_pre_first_run h0 (gfpg_get_first_leaf _) hR (gfpg_get_rest_leaf _) hl,
      (gfpg_rel_none_iff _).2 ⟨0, rfl⟩⟩
  | cons t ts =>
    obtain ⟨s1, c1, hR, hrel1⟩ := gfpg_pre_round_step (some (tA + 1, tB + 1))
      (.fork (Tree.num (tA + 1)) (Tree.num (tB + 1))) t ((gfpg_rel_some_iff _ _ _).2 rfl)
    obtain ⟨f, k, hs, hf⟩ := gfpg_pre_session ts _ s1 hrel1
    exact ⟨f, _, gfpg_pre_first_run h0 (gfpg_get_first_cons _ t (Tree.encEnv ts)) hR
      (gfpg_get_rest_cons _ t (Tree.encEnv ts)) (gfp_loop_exec hs), hf⟩

/-- A `stem` list spine is refused (the result is `leaf`, a failing numeral). -/
theorem gfpg_preflight_stem_spine (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (u : Tree) :
    ∃ c, Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (.stem u)) .leaf c := by
  unfold gfpgTok at hA hB
  obtain ⟨mA, rA, rfl⟩ := hA
  obtain ⟨mB, rB, rfl⟩ := hB
  have hp := gfp_probe_exec mA rA mB rB (Tree.num tA) (Tree.num tB) (.stem u)
  have h0 := r15NetCompose_cost hp (gfpg_pre_init tA tB)
  have hR := gfpg_pre_round_reject (.fork (Tree.num (tA + 1)) (Tree.num (tB + 1))) (.stem u)
    (gfpg_decode_stem u)
  have hl : Tree.EvalC (gfpLoop gfpgPreRound) (.fork .leaf (.stem u)) .leaf 27 :=
    r15NetCompose_cost (Tree.EvalC.stem (gfpLoopBody gfpgPreRound) (.fork .leaf (.stem u)))
      (gfp_loop_body_malformed gfpgPreRound .leaf u)
  exact ⟨_, gfpg_pre_first_run h0 (gfpg_get_first_stem _ u) hR (gfpg_get_rest_stem _ u) hl⟩

/-! ## Native preflight: funded canonical lists pass, short or malformed fail -/

def gfpgPreLoopW : List (Bool × Bool) → Nat
  | [] => 33
  | (a, b) :: rs => r15NetTableW gfpReqRows (gfpReq a b) + 90 + gfpgPreLoopW rs + 100

theorem gfpg_pre_session_funded (rs : List (Bool × Bool)) :
    ∀ x y : Nat, gfpSession gfpgPreRound
      (.fork (Tree.num (x + 2 * rs.length)) (Tree.num (y + 2 * rs.length))) (gfpReqs rs)
      (.fork (Tree.num x) (Tree.num y)) (gfpgPreLoopW rs) := by
  induction rs with
  | nil =>
    intro x y
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact gfpSession.nil _
  | cons r rs ih =>
    intro x y
    obtain ⟨a, b⟩ := r
    have e1 : x + 2 * ((a, b) :: rs).length = x + 2 * rs.length + 2 := by
      simp only [List.length_cons]
      omega
    have e2 : y + 2 * ((a, b) :: rs).length = y + 2 * rs.length + 2 := by
      simp only [List.length_cons]
      omega
    rw [e1, e2]
    have hstep : Tree.EvalC gfpgPreRound
        (.fork (.fork (Tree.num (x + 2 * rs.length + 2)) (Tree.num (y + 2 * rs.length + 2))) (gfpReq a b))
        (.fork (Tree.num (x + 2 * rs.length)) (Tree.num (y + 2 * rs.length)))
        (r15NetTableW gfpReqRows (gfpReq a b) + 90) :=
      (gfpg_pre_round_accept a b
        (gfpg_step_fork (gfpg_budget_ok (x + 2 * rs.length) (y + 2 * rs.length)))).cast (by omega)
    exact gfpSession.cons hstep (ih x y)

/-- Exact preflight count on a funded canonical history: one exact table
lookup per element plus fixed costs. -/
theorem gfpg_preflight_funded (PA PB : Tree) (m n : Nat) (a1 b1 : Bool) (rs : List (Bool × Bool))
    (hA : gfpgTok PA (m + 2 * rs.length + 1)) (hB : gfpgTok PB (n + 2 * rs.length + 1)) :
    Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
      (.fork (Tree.num m) (Tree.num n))
      (r15NetTableW gfpReqRows (gfpReq a1 b1) + gfpgPreLoopW rs + 204) := by
  unfold gfpgTok at hA hB
  obtain ⟨mA, rA, rfl⟩ := hA
  obtain ⟨mB, rB, rfl⟩ := hB
  have hp := gfp_probe_exec mA rA mB rB (Tree.num (m + 2 * rs.length + 1)) (Tree.num (n + 2 * rs.length + 1))
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))
  have hi : Tree.EvalC gfpgPreInit
      (.fork (Tree.num (m + 2 * rs.length + 1)) (Tree.num (n + 2 * rs.length + 1)))
      (.fork (Tree.num (m + 2 * rs.length + 2)) (Tree.num (n + 2 * rs.length + 2))) 20 :=
    gfpg_pre_init _ _
  have hR := gfpg_pre_round_accept a1 b1
    (gfpg_step_fork (gfpg_budget_ok (m + 2 * rs.length) (n + 2 * rs.length)))
  have hl := gfp_loop_exec (gfpg_pre_session_funded rs m n)
  exact (gfpg_pre_first_run (r15NetCompose_cost hp hi) (gfpg_get_first_cons _ _ _) hR
    (gfpg_get_rest_cons _ _ _) hl).cast (by omega)

theorem gfpg_pre_fold_short (rs : List (Bool × Bool)) :
    ∀ x y : Nat, (x < 2 * rs.length ∨ y < 2 * rs.length) → gfpgPreFold (some (x, y)) (gfpReqs rs) = none := by
  induction rs with
  | nil =>
    intro x y h
    simp only [List.length_nil] at h
    exact absurd h (by omega)
  | cons r rs ih =>
    intro x y h
    obtain ⟨a, b⟩ := r
    have e : gfpgPreFold (some (x, y)) (gfpReqs ((a, b) :: rs)) = gfpgPreFold (gfpgDebitSpec x y) (gfpReqs rs) := by
      change gfpgPreFold (gfpgPreNext (some (x, y)) (gfpReq a b)) (gfpReqs rs) = _
      simp only [gfpgPreNext, gfp_req_decode_req]
    rw [e]
    rcases gfpg_debit_spec_cases x y with ⟨x', y', hx, hy, hd⟩ | ⟨_, hd⟩
    · rw [hd]
      apply ih
      simp only [List.length_cons] at h
      omega
    · rw [hd]
      exact gfpg_pre_fold_none _

theorem gfpg_pre_fold_malformed (ts : List Tree) :
    ∀ o, (∃ t ∈ ts, gfpReqDecode t = none) → gfpgPreFold o ts = none := by
  induction ts with
  | nil =>
    intro o h
    obtain ⟨t, ht, _⟩ := h
    cases ht
  | cons t ts ih =>
    intro o h
    obtain ⟨u, hu, hd⟩ := h
    rcases List.mem_cons.1 hu with heq | hu'
    · rw [heq] at hd
      change gfpgPreFold (gfpgPreNext o t) ts = none
      rw [gfpg_pre_next_bad o t hd]
      exact gfpg_pre_fold_none ts
    · exact ih (gfpgPreNext o t) ⟨u, hu', hd⟩

/-- Soundness of a pass: only canonical lists within both allowances. -/
theorem gfpg_pre_fold_sound (ts : List Tree) :
    ∀ x y p, gfpgPreFold (some (x, y)) ts = some p →
      ∃ rs : List (Bool × Bool), ts = gfpReqs rs ∧ 2 * rs.length ≤ x ∧ 2 * rs.length ≤ y ∧
        p = (x - 2 * rs.length, y - 2 * rs.length) := by
  induction ts with
  | nil =>
    intro x y p h
    have h' : some (x, y) = some p := h
    cases h'
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons t ts ih =>
    intro x y p h
    change gfpgPreFold (gfpgPreNext (some (x, y)) t) ts = some p at h
    cases hd : gfpReqDecode t with
    | none =>
      rw [gfpg_pre_next_bad (some (x, y)) t hd, gfpg_pre_fold_none] at h
      cases h
    | some r =>
      obtain ⟨a, b⟩ := r
      have ht : t = gfpReq a b := gfp_req_decode_sound t (a, b) hd
      have e : gfpgPreNext (some (x, y)) t = gfpgDebitSpec x y := by
        simp only [gfpgPreNext, hd]
      rw [e] at h
      rcases gfpg_debit_spec_cases x y with ⟨x', y', hx, hy, hds⟩ | ⟨_, hds⟩
      · rw [hds] at h
        obtain ⟨rs, hts, h1, h2, hp⟩ := ih x' y' p h
        subst hx
        subst hy
        refine ⟨(a, b) :: rs, ?_, ?_, ?_, ?_⟩
        · show t :: ts = gfpReq a b :: gfpReqs rs
          rw [ht, hts]
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
        · rw [hp]
          simp only [List.length_cons]
          congr 1 <;> omega
      · rw [hds, gfpg_pre_fold_none] at h
        cases h

theorem gfpg_pre_spec_sound (tA tB : Nat) (ts : List Tree) (p : Nat × Nat)
    (h : gfpgPreSpec tA tB ts = some p) :
    ∃ a1 b1 rs, ts = gfpReq a1 b1 :: gfpReqs rs ∧ 2 * rs.length + 1 ≤ tA ∧ 2 * rs.length + 1 ≤ tB ∧
      p = (tA - (2 * rs.length + 1), tB - (2 * rs.length + 1)) := by
  cases ts with
  | nil =>
    change (none : Option (Nat × Nat)) = some p at h
    cases h
  | cons t ts =>
    obtain ⟨rs, hts, h1, h2, hp⟩ := gfpg_pre_fold_sound (t :: ts) (tA + 1) (tB + 1) p h
    cases rs with
    | nil =>
      change t :: ts = ([] : List Tree) at hts
      cases hts
    | cons r rs =>
      obtain ⟨a1, b1⟩ := r
      refine ⟨a1, b1, rs, hts, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at h1
        omega
      · simp only [List.length_cons] at h2
        omega
      · rw [hp]
        simp only [List.length_cons]
        congr 1 <;> omega

/-- If the executed preflight returns a counter pair, the list is a nonempty
canonical history within both allowances, and the counters are exactly the
allowances the session will leave. -/
theorem gfpg_preflight_pass_sound (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (u v : Tree) (c : Nat)
    (h : Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv ts)) (.fork u v) c) :
    ∃ a1 b1 rs, ts = gfpReq a1 b1 :: gfpReqs rs ∧ 2 * rs.length + 1 ≤ tA ∧ 2 * rs.length + 1 ≤ tB ∧
      u = Tree.num (tA - (2 * rs.length + 1)) ∧ v = Tree.num (tB - (2 * rs.length + 1)) := by
  obtain ⟨f, c', hf, hrel⟩ := gfpg_preflight_exec PA PB tA tB hA hB ts
  have he := (Tree.EvalC.det h hf).1
  cases hs : gfpgPreSpec tA tB ts with
  | none =>
    rw [hs] at hrel
    obtain ⟨k, hk⟩ := (gfpg_rel_none_iff f).1 hrel
    rw [hk] at he
    exact absurd he.symm (gfpg_num_ne_fork k u v)
  | some p =>
    obtain ⟨x, y⟩ := p
    rw [hs] at hrel
    have hf' := (gfpg_rel_some_iff x y f).1 hrel
    rw [hf'] at he
    obtain ⟨a1, b1, rs, hts, h1, h2, hp⟩ := gfpg_pre_spec_sound tA tB ts (x, y) hs
    injection hp with hx hy
    injection he with hu hv
    exact ⟨a1, b1, rs, hts, h1, h2, by rw [hu, hx], by rw [hv, hy]⟩

/-! ## The core: double-query selection, retaining repair, retaining stage 3 -/

def gfpgQuery (w : Bool) : Tree := gfbComp (gnpSignalRequest w) (gfbComp Tree.fstT Tree.fstT)

def gfpgSelBoth : Tree := gnpPairPrograms (gfpgQuery true) (gfpgQuery false)

/-- The frozen query feeds the paid repair under the compiled retaining wrapper. -/
def gfpgRun : Tree := gfbComp (gfpRetain gfpRepair) (gnpPairPrograms Tree.sndT gfpFRSelect)

/-- Selection rejected: keep the network, tag `tt`. -/
def gfpgRej : Tree := gnpPairPrograms Tree.sndT (.fork .leaf Tree.tt)

def gfpgZ : Tree := .fork (.fork gfpgRun (.fork .leaf gfpgRej)) (.fork .leaf (.fork .leaf gfpgRej))

def gfpgY0 : Tree := .fork (.fork gfpgRej gfpgZ) (.fork .leaf (.fork .leaf gfpgRej))

def gfpgY1 : Tree :=
  .fork (.fork gfpgZ (.fork .leaf (.fork .leaf gfpgRej))) (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej)))

/-- On `fork q1 q0`: `(tt, leaf)` and `(leaf, tt)` select `gfpgRun`; every
other pair selects `gfpgRej`. -/
def gfpgSelDisp : Tree :=
  .fork (.fork .leaf .leaf) (.fork (.fork gfpgY0 gfpgY1) (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej))))

def gfpgSelect : Tree := .fork (.stem (gfbComp gfpgSelDisp gfpgSelBoth)) Tree.idT

def gfpgStage2 : Tree := gnpPairPrograms Tree.fstT gfpgSelect

def gfpgCore : Tree := gfbComp gfpGuardStage3 (gfbComp gfpgStage2 gfpFRStage1)

theorem gfpg_sel_disp_valid (c : Bool) :
    Tree.EvalC gfpgSelDisp (.fork (gtBool c) (gtBool (!c))) gfpgRun 4 := by
  cases c
  · exact Tree.EvalC.tfork
      (Tree.EvalC.tleaf gfpgY0 gfpgY1 (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej))))
      (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpgRun (.fork .leaf gfpgRej) (.fork .leaf (.fork .leaf gfpgRej))))
  · exact Tree.EvalC.tfork
      (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpgZ (.fork .leaf (.fork .leaf gfpgRej))
        (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej)))))
      (Tree.EvalC.tleaf gfpgRun (.fork .leaf gfpgRej) (.fork .leaf (.fork .leaf gfpgRej)))

theorem gfpg_sel_disp_both_reject : Tree.EvalC gfpgSelDisp (.fork .leaf .leaf) gfpgRej 3 :=
  Tree.EvalC.tfork
    (Tree.EvalC.tleaf gfpgY0 gfpgY1 (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej))))
    (Tree.EvalC.tleaf gfpgRej gfpgZ (.fork .leaf (.fork .leaf gfpgRej)))

theorem gfpg_sel_disp_both_accept : Tree.EvalC gfpgSelDisp (.fork Tree.tt Tree.tt) gfpgRej 5 :=
  Tree.EvalC.tfork
    (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpgZ (.fork .leaf (.fork .leaf gfpgRej))
      (.fork .leaf (.fork .leaf (.fork .leaf gfpgRej)))))
    (Tree.EvalC.tstem (Tree.EvalC.k gfpgRej .leaf))

theorem gfpg_rej_exec (S N : Tree) : Tree.EvalC gfpgRej (.fork S N) (.fork N Tree.tt) 12 :=
  (gnpPairPrograms_exec (Tree.gcSnd S N) (Tree.EvalC.k Tree.tt (.fork S N))).cast (by omega)

theorem gfpg_decide_true (c : Bool) : decide (c = true) = c := by cases c <;> rfl

theorem gfpg_decide_false (c : Bool) : decide (c = false) = !c := by cases c <;> rfl

/-- On every canonical Signal state the two queries are complementary, so the
rejection branch is unreachable there. -/
theorem gfpg_queries_canonical (s : gnpSignalData) (tokens : Nat) :
    ∃ u v, Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode tokens s) (gfpRepairMsg s.choice) u ∧
      Tree.EvalC (gnpSignalRequest false) (gnpSignalDataCode tokens s) (gtBool (!s.choice)) v := by
  obtain ⟨u, hu⟩ := gnpSignal_request_exec s tokens true
  obtain ⟨v, hv⟩ := gnpSignal_request_exec s tokens false
  rw [gfp_fr_msg_of_query] at hu
  rw [gfpg_decide_false] at hv
  exact ⟨_, _, hu, hv⟩

theorem gfpg_query_run {DA DB N R : Tree} {u : Nat} (w : Bool)
    (h : Tree.EvalC (gnpSignalRequest w) DA R u) :
    Tree.EvalC (gfpgQuery w) (.fork (.fork DA DB) N) R (u + 10) :=
  (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst (.fork DA DB) N) (Tree.gcFst DA DB)) h).cast (by omega)

theorem gfpg_sel_both_exec {DA DB N : Tree} {c : Bool} {u v : Nat}
    (hu : Tree.EvalC (gnpSignalRequest true) DA (gfpRepairMsg c) u)
    (hv : Tree.EvalC (gnpSignalRequest false) DA (gtBool (!c)) v) :
    Tree.EvalC gfpgSelBoth (.fork (.fork DA DB) N) (.fork (gtBool c) (gtBool (!c))) (u + v + 25) :=
  (gnpPairPrograms_exec (gfpg_query_run (DB := DB) (N := N) true hu)
    (gfpg_query_run (DB := DB) (N := N) false hv)).cast (by omega)

/-- Core success: same session, same frozen query, same paid repair, same
realization; the selection additionally ran the `false` query. -/
theorem gfpg_core_success {X DA DB N N' RO : Tree} {c : Bool} {q u v j r : Nat}
    (hd : Tree.EvalC gfpDriver X (.fork DA DB) q)
    (hu : Tree.EvalC (gnpSignalRequest true) DA (gfpRepairMsg c) u)
    (hv : Tree.EvalC (gnpSignalRequest false) DA (gtBool (!c)) v)
    (hj : Tree.EvalC gfpRepair (.fork N (gfpRepairMsg c)) N' j)
    (hN : ∃ a b, N' = .fork a b)
    (hr : Tree.EvalC gfpRealize N' RO r) :
    ∃ k, Tree.EvalC gfpgCore (.fork X N) (.fork (.fork DA DB) (.fork N' RO)) k := by
  obtain ⟨a, b, rfl⟩ := hN
  obtain ⟨w, hw⟩ := gfp_retain_success hj
  have hS := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst X N) hd) (Tree.gcSnd X N)
  have hboth := gfpg_sel_both_exec (DB := DB) (N := N) hu hv
  have hrun : Tree.EvalC gfpgRun (.fork (.fork DA DB) N) (.stem (.fork a b)) (u + w + 23) :=
    (r15NetCompose_cost
      (gnpPairPrograms_exec (Tree.gcSnd (.fork DA DB) N) (gfpg_query_run (DB := DB) (N := N) true hu))
      hw).cast (by omega)
  have hsel := Tree.EvalC.s (r15NetCompose_cost hboth (gfpg_sel_disp_valid c))
    (gtiI_run (.fork (.fork DA DB) N)) hrun
  have hR := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) N) hsel
  have hG := r15NetCompose_cost (Tree.gcSnd (.fork DA DB) (.stem (.fork a b))) (gnpRoute_unwrap (.fork a b))
  have hSucc := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) (.stem (.fork a b)))
    (gnpPairPrograms_exec hG (r15NetCompose_cost hG hr))
  have hT := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcSnd (.fork DA DB) (.stem (.fork a b)))
      (gfp_guard_dispatch_succ (.fork a b)))
    (gtiI_run (.fork (.fork DA DB) (.stem (.fork a b)))) hSucc
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost hS hR) hT⟩

/-- Core repair refusal: exact count; the ORIGINAL network is retained. -/
theorem gfpg_core_refused {X DA DB N : Tree} {c : Bool} {q u v j : Nat}
    (hd : Tree.EvalC gfpDriver X (.fork DA DB) q)
    (hu : Tree.EvalC (gnpSignalRequest true) DA (gfpRepairMsg c) u)
    (hv : Tree.EvalC (gnpSignalRequest false) DA (gtBool (!c)) v)
    (hj : Tree.EvalC gfpRepair (.fork N (gfpRepairMsg c)) .leaf j) :
    Tree.EvalC gfpgCore (.fork X N) (.fork (.fork DA DB) (.fork N .leaf)) (q + 2 * u + v + j + 118) := by
  have hS := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst X N) hd) (Tree.gcSnd X N)
  have hboth := gfpg_sel_both_exec (DB := DB) (N := N) hu hv
  have hrun : Tree.EvalC gfpgRun (.fork (.fork DA DB) N) (.fork N .leaf) (u + j + 34) :=
    (r15NetCompose_cost
      (gnpPairPrograms_exec (Tree.gcSnd (.fork DA DB) N) (gfpg_query_run (DB := DB) (N := N) true hu))
      (gfp_retain_refusal hj)).cast (by omega)
  have hsel : Tree.EvalC gfpgSelect (.fork (.fork DA DB) N) (.fork N .leaf) (2 * u + v + j + 70) :=
    (Tree.EvalC.s (r15NetCompose_cost hboth (gfpg_sel_disp_valid c))
      (gtiI_run (.fork (.fork DA DB) N)) hrun).cast (by omega)
  have hR := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) N) hsel
  have hT := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcSnd (.fork DA DB) (.fork N .leaf)) (gfp_guard_dispatch_refuse N .leaf))
    (gtiI_run (.fork (.fork DA DB) (.fork N .leaf)))
    (gtiI_run (.fork (.fork DA DB) (.fork N .leaf)))
  exact (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)

/-- Core selection rejection, for ANY state whose two queries both reject:
no repair runs, the network is retained and tagged `tt`. -/
theorem gfpg_core_rejected {X DA DB N : Tree} {q w : Nat}
    (hd : Tree.EvalC gfpDriver X (.fork DA DB) q)
    (hb : Tree.EvalC gfpgSelBoth (.fork (.fork DA DB) N) (.fork .leaf .leaf) w) :
    Tree.EvalC gfpgCore (.fork X N) (.fork (.fork DA DB) (.fork N Tree.tt)) (q + w + 70) := by
  have hS := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst X N) hd) (Tree.gcSnd X N)
  have hsel : Tree.EvalC gfpgSelect (.fork (.fork DA DB) N) (.fork N Tree.tt) (w + 22) :=
    (Tree.EvalC.s (r15NetCompose_cost hb gfpg_sel_disp_both_reject)
      (gtiI_run (.fork (.fork DA DB) N)) (gfpg_rej_exec (.fork DA DB) N)).cast (by omega)
  have hR := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) N) hsel
  have hT := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcSnd (.fork DA DB) (.fork N Tree.tt)) (gfp_guard_dispatch_refuse N Tree.tt))
    (gtiI_run (.fork (.fork DA DB) (.fork N Tree.tt)))
    (gtiI_run (.fork (.fork DA DB) (.fork N Tree.tt)))
  exact (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)

/-! ## The gate -/

/-- Preflight result: a fork (pass) selects `gfpgCore`; a numeral (`leaf` or a
`stem`) selects the program `leaf`, which returns `stem` of the input. -/
def gfpgGateDisp : Tree := .fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf gfpgCore))

def gfpgGate : Tree := .fork (.stem (gfbComp gfpgGateDisp (gfbComp gfpgPreflight Tree.fstT))) Tree.idT

theorem gfpg_gate_disp_fork (u v : Tree) : Tree.EvalC gfpgGateDisp (.fork u v) gfpgCore 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf gfpgCore) u) (Tree.EvalC.k gfpgCore v)

theorem gfpg_gate_pass {X N R u v : Tree} {c k : Nat}
    (hp : Tree.EvalC gfpgPreflight X (.fork u v) c) (hc : Tree.EvalC gfpgCore (.fork X N) R k) :
    Tree.EvalC gfpgGate (.fork X N) R (c + k + 15) :=
  (Tree.EvalC.s (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst X N) hp) (gfpg_gate_disp_fork u v))
    (gtiI_run (.fork X N)) hc).cast (by omega)

/-- Preflight refusal: the output is the input, tagged by `stem`. The
selected continuation is the program `leaf`; nothing else runs. -/
theorem gfpg_gate_refuse {X N : Tree} {c : Nat} (k : Nat) (hp : Tree.EvalC gfpgPreflight X (Tree.num k) c) :
    ∃ d, d ≤ 2 ∧ Tree.EvalC gfpgGate (.fork X N) (.stem (.fork X N)) (c + d + 13) := by
  have h0 := r15NetCompose_cost (Tree.gcFst X N) hp
  cases k with
  | zero =>
    have hd : Tree.EvalC gfpgGateDisp .leaf .leaf 1 :=
      Tree.EvalC.tleaf .leaf (.fork .leaf .leaf) (.fork .leaf (.fork .leaf gfpgCore))
    exact ⟨1, by omega, (Tree.EvalC.s (r15NetCompose_cost h0 hd) (gtiI_run (.fork X N))
      (Tree.EvalC.leaf (.fork X N))).cast (by omega)⟩
  | succ k =>
    have hd : Tree.EvalC gfpgGateDisp (.stem (Tree.num k)) .leaf 2 :=
      Tree.EvalC.tstem (Tree.EvalC.k .leaf (Tree.num k))
    exact ⟨2, by omega, (Tree.EvalC.s (r15NetCompose_cost h0 hd) (gtiI_run (.fork X N))
      (Tree.EvalC.leaf (.fork X N))).cast (by omega)⟩

/-- Any input whose native preflight fails is refused, with peers and
network returned unchanged. No peer validity is assumed. -/
theorem gfpg_gate_refuses_of_spec (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (N : Tree) (hs : gfpgPreSpec tA tB ts = none) :
    ∃ c k d, d ≤ 2 ∧
      Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv ts)) (Tree.num k) c ∧
      Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) (Tree.encEnv ts)) N)
        (.stem (.fork (.fork (.fork PA PB) (Tree.encEnv ts)) N)) (c + d + 13) := by
  obtain ⟨f, c, hp, hf⟩ := gfpg_preflight_exec PA PB tA tB hA hB ts
  rw [hs] at hf
  obtain ⟨k, hk⟩ := (gfpg_rel_none_iff f).1 hf
  subst hk
  obtain ⟨d, hd, hg⟩ := gfpg_gate_refuse (N := N) k hp
  exact ⟨c, k, d, hd, hp, hg⟩

/-- Underfunded canonical history (finding N2's regime): refused before the
session. -/
theorem gfpg_gate_underfunded (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool))
    (tA tB : Nat) (N : Tree) (hlow : tA < 2 * rs.length + 1 ∨ tB < 2 * rs.length + 1) :
    ∃ c k d, d ≤ 2 ∧
      Tree.EvalC gfpgPreflight
        (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))) (Tree.num k) c ∧
      Tree.EvalC gfpgGate
        (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))) N)
        (.stem (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))) N)) (c + d + 13) := by
  have hs : gfpgPreSpec tA tB (gfpReq a1 b1 :: gfpReqs rs) = none :=
    gfpg_pre_fold_short ((a1, b1) :: rs) (tA + 1) (tB + 1) (by simp only [List.length_cons]; omega)
  exact gfpg_gate_refuses_of_spec _ _ tA tB (gfpg_peer_tok tA pA) (gfpg_peer_tok tB pB) _ N hs

/-- Any raw list with a non-canonical element is refused. -/
theorem gfpg_gate_malformed (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (N : Tree) (hbad : ∃ t ∈ ts, gfpReqDecode t = none) :
    ∃ c k d, d ≤ 2 ∧
      Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv ts)) (Tree.num k) c ∧
      Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) (Tree.encEnv ts)) N)
        (.stem (.fork (.fork (.fork PA PB) (Tree.encEnv ts)) N)) (c + d + 13) := by
  have hs : gfpgPreSpec tA tB ts = none := by
    cases ts with
    | nil => rfl
    | cons t ts => exact gfpg_pre_fold_malformed (t :: ts) (some (tA + 1, tB + 1)) hbad
  exact gfpg_gate_refuses_of_spec PA PB tA tB hA hB ts N hs

/-- The empty history is refused (the frozen first round has no guard). -/
theorem gfpg_gate_empty (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB) (N : Tree) :
    ∃ c k d, d ≤ 2 ∧
      Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (Tree.encEnv [])) (Tree.num k) c ∧
      Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) (Tree.encEnv [])) N)
        (.stem (.fork (.fork (.fork PA PB) (Tree.encEnv [])) N)) (c + d + 13) :=
  gfpg_gate_refuses_of_spec PA PB tA tB hA hB [] N rfl

theorem gfpg_gate_stem_spine (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (u N : Tree) :
    ∃ c, Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) (.stem u)) N)
      (.stem (.fork (.fork (.fork PA PB) (.stem u)) N)) c := by
  obtain ⟨c, hp⟩ := gfpg_preflight_stem_spine PA PB tA tB hA hB u
  obtain ⟨d, _, hg⟩ := gfpg_gate_refuse (N := N) 0 hp
  exact ⟨_, hg⟩

/-- Success agreement: on funded canonical inputs with valid peers whose
last B request selects an admitted change, the gate returns exactly the
frozen program's output. -/
theorem gfpg_gate_success_agrees (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2)) :
    Tree.Eval gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    Tree.Eval gfpgGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) := by
  obtain ⟨⟨q, qu, j, r, hd, hu, hj, hr, hf⟩, _⟩ :=
    gfp_form_repair_family pA pB hA hB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel
  refine ⟨hf.eval, ?_⟩
  obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨v, hv⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m false
  rw [cA, gfpg_decide_false] at hv
  obtain ⟨k, hk⟩ := gfpg_core_success hd hu hv hj ⟨_, _, rfl⟩ hr
  have hp := gfpg_preflight_funded (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
    (gnpSignalPeerCode (n + 2 * rs.length + 1) pB) m n a1 b1 rs (gfpg_peer_tok _ _) (gfpg_peer_tok _ _)
  exact (gfpg_gate_pass hp hk).eval

/-- Repair refusal after a passed preflight: exact count, the ORIGINAL
network retained. The session ran, so the peers are the advanced states
(`gfp_refusal_peers_advanced`). -/
theorem gfpg_gate_repair_refused (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat)
    (hout : gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf) :
    ∃ q u v j,
      Tree.EvalC gfpDriver (gfpFRInput pA pB a1 b1 rs m n) (gfpFRSession pA pB a1 b1 rs m n) q ∧
      Tree.EvalC (gnpSignalRequest true) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gfpRepairMsg (gfpLastPair (a1, b1) rs).2) u ∧
      Tree.EvalC (gnpSignalRequest false) (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
        (gtBool (!(gfpLastPair (a1, b1) rs).2)) v ∧
      Tree.EvalC gfpRepair (.fork (gfpNetCode f0 f1 f2 t) (gfpRepairMsg (gfpLastPair (a1, b1) rs).2))
        .leaf j ∧
      Tree.EvalC gfpgGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf))
        (r15NetTableW gfpReqRows (gfpReq a1 b1) + gfpgPreLoopW rs + 204 + (q + 2 * u + v + j + 118) + 15) := by
  obtain ⟨cA, _, _, _⟩ := gfp_session_last pA pB a1 b1 rs
  obtain ⟨r1, s, _, _, hd, _, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨u, hu⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m true
  rw [cA, gfp_fr_msg_of_query] at hu
  obtain ⟨v, hv⟩ := gnpSignal_request_exec (gfpSessionFinal pA pB a1 b1 rs).1 m false
  rw [cA, gfpg_decide_false] at hv
  obtain ⟨j, hj⟩ := gfp_repair_canonical_exec f0 f1 f2 t (gfpLastPair (a1, b1) rs).2
  rw [hout] at hj
  have hc := gfpg_core_refused hd hu hv hj
  have hp := gfpg_preflight_funded (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
    (gnpSignalPeerCode (n + 2 * rs.length + 1) pB) m n a1 b1 rs (gfpg_peer_tok _ _) (gfpg_peer_tok _ _)
  exact ⟨r1 + s + 45, u + 31, v + 31, j, hd, hu, hv, hj, (gfpg_gate_pass hp hc).cast (by omega)⟩

/-- Selection rejection after a passed preflight, for ANY state whose two
queries both reject. Hypothetical on canonical states
(`gfpg_queries_canonical`). -/
theorem gfpg_gate_rejected {X N DA DB u v : Tree} {c q w : Nat}
    (hp : Tree.EvalC gfpgPreflight X (.fork u v) c)
    (hd : Tree.EvalC gfpDriver X (.fork DA DB) q)
    (hb : Tree.EvalC gfpgSelBoth (.fork (.fork DA DB) N) (.fork .leaf .leaf) w) :
    Tree.EvalC gfpgGate (.fork X N) (.fork (.fork DA DB) (.fork N Tree.tt)) (c + (q + w + 70) + 15) :=
  gfpg_gate_pass hp (gfpg_core_rejected hd hb)

/-! ## N3: the rejection indication is separated from a false selection -/

/-- The frozen selector's legitimate `false` is literally `leaf`, the same
tree as a checker rejection. -/
theorem gfpg_frozen_select_conflates : gfpRepairMsg false = (Tree.leaf : Tree) := rfl

theorem gfpg_tt_ne_leaf : (Tree.tt : Tree) ≠ Tree.leaf := by
  intro h
  change Tree.stem Tree.leaf = Tree.leaf at h
  cases h

theorem gfpg_selection_separated :
    Tree.EvalC gfpgSelDisp (.fork (gtBool false) (gtBool true)) gfpgRun 4 ∧
    Tree.EvalC gfpgSelDisp (.fork (gtBool true) (gtBool false)) gfpgRun 4 ∧
    Tree.EvalC gfpgSelDisp (.fork .leaf .leaf) gfpgRej 3 ∧
    Tree.EvalC gfpgSelDisp (.fork Tree.tt Tree.tt) gfpgRej 5 ∧
    (Tree.tt : Tree) ≠ Tree.leaf :=
  ⟨gfpg_sel_disp_valid false, gfpg_sel_disp_valid true, gfpg_sel_disp_both_reject,
    gfpg_sel_disp_both_accept, gfpg_tt_ne_leaf⟩

/-! ## N2: stale selection by the frozen program, refused by the gate -/

/-- One token for A, two requests: the second round cannot be served. -/
def gfpgStaleInput (pA pB : gnpSignalPeer) (a1 b1 a2 b2 : Bool) (n : Nat) : Tree :=
  .fork (.fork (gnpSignalPeerCode 1 pA) (gnpSignalPeerCode (n + 3) pB))
    (Tree.encEnv [gfpReq a1 b1, gfpReq a2 b2])

/-- The frozen driver on the stale input: round 1 runs, round 2 is refused
by the exhausted guard, and the output is the ONE-round session state. -/
theorem gfpg_stale_driver (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 a2 b2 : Bool) (n : Nat) :
    ∃ q, Tree.EvalC gfpDriver (gfpgStaleInput pA pB a1 b1 a2 b2 n)
      (gfpFRSession pA pB a1 b1 [] 0 (n + 2)) q := by
  obtain ⟨_, _, _, _, _, h1, _, _⟩ := gfp_round1_exec pA pB 0 (n + 2) a1 b1 hA hB
  obtain ⟨k, hk⟩ := gfp_session_exhausted (gfpFirstResult pA a1 b1) (gfpFirstResult pB b1 a1)
    0 (n + 2) (by omega) [gfpReq a2 b2]
  have hl := gfp_loop_exec hk
  have hS0 := Tree.gcFst (.fork (gnpSignalPeerCode 1 pA) (gnpSignalPeerCode (n + 3) pB))
    (.fork (gfpReq a1 b1) (Tree.encEnv [gfpReq a2 b2]))
  have hR1 := r15NetCompose_cost
    (Tree.gcSnd (.fork (gnpSignalPeerCode 1 pA) (gnpSignalPeerCode (n + 3) pB))
      (.fork (gfpReq a1 b1) (Tree.encEnv [gfpReq a2 b2])))
    (Tree.gcFst (gfpReq a1 b1) (Tree.encEnv [gfpReq a2 b2]))
  have hT := r15NetCompose_cost
    (Tree.gcSnd (.fork (gnpSignalPeerCode 1 pA) (gnpSignalPeerCode (n + 3) pB))
      (.fork (gfpReq a1 b1) (Tree.encEnv [gfpReq a2 b2])))
    (Tree.gcSnd (gfpReq a1 b1) (Tree.encEnv [gfpReq a2 b2]))
  have hfirst := gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hS0 hR1) h1) hT
  exact ⟨_, r15NetCompose_cost hfirst hl⟩

/-- Assemble a frozen composite run from its four subruns. -/
theorem gfpg_frozen_assemble {X DA DB N N' RO : Tree} {c : Bool} {q u j r : Nat}
    (hd : Tree.EvalC gfpDriver X (.fork DA DB) q)
    (hu : Tree.EvalC (gnpSignalRequest true) DA (gfpRepairMsg c) u)
    (hj : Tree.EvalC gfpRepair (.fork N (gfpRepairMsg c)) N' j)
    (hr : Tree.EvalC gfpRealize N' RO r) :
    Tree.EvalC gfpFormRepair (.fork X N) (.fork (.fork DA DB) (.fork N' RO)) (q + u + j + r + 78) := by
  have hS := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst X N) hd) (Tree.gcSnd X N)
  have hsel := r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst (.fork DA DB) N) (Tree.gcFst DA DB)) hu
  have hR := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) N)
    (r15NetCompose_cost (gnpPairPrograms_exec (Tree.gcSnd (.fork DA DB) N) hsel) hj)
  have hT := gnpPairPrograms_exec (Tree.gcFst (.fork DA DB) N')
    (gnpPairPrograms_exec (Tree.gcSnd (.fork DA DB) N')
      (r15NetCompose_cost (Tree.gcSnd (.fork DA DB) N') hr))
  exact (r15NetCompose_cost (r15NetCompose_cost hS hR) hT).cast (by omega)

/-- N2 as a Lean regression for the FROZEN program: on the underfunded input
it pays for and performs the repair selected by B's FIRST request `b1`; B's
last request `b2` was never served (A's returned choice is `b1`). -/
theorem gfpg_frozen_stale (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 a2 b2 : Bool) (n : Nat) (f0 f1 f2 : Bool) (t : Nat)
    (g0 g1 g2 : Bool) (hsel : gfpSelChange (f0, f1, f2) b1 = some (g0, g1, g2)) :
    Tree.Eval gfpFormRepair (.fork (gfpgStaleInput pA pB a1 b1 a2 b2 n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 [] 0 (n + 2)) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    (gfpSessionFinal pA pB a1 b1 []).1.choice = b1 ∧
    (gfpLastPair (a1, b1) [(a2, b2)]).2 = b2 := by
  obtain ⟨q, hd⟩ := gfpg_stale_driver pA pB hA hB a1 b1 a2 b2 n
  obtain ⟨⟨_, _, _, _, _, hu, hj, hr, _⟩, _⟩ :=
    gfp_form_repair_family pA pB hA hB a1 b1 [] 0 (n + 2) f0 f1 f2 t g0 g1 g2 hsel
  exact ⟨(gfpg_frozen_assemble hd hu hj hr).eval, (gfp_session_last pA pB a1 b1 []).1, rfl⟩

/-- Concrete instance: start (F,F,T), B's requests `false` then `true`. The
frozen program closes C–A (selected by the stale `false`); B's served last
request `true` would have selected opening A–B, a different network. -/
theorem gfpg_frozen_stale_example (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 a2 : Bool) (n t : Nat) :
    Tree.Eval gfpFormRepair
      (.fork (gfpgStaleInput pA pB a1 false a2 true n) (gfpNetCode false false true (t + 1)))
      (.fork (gfpFRSession pA pB a1 false [] 0 (n + 2))
        (.fork (gfpNetCode false false false t) (gfpRealizeOut false false false))) ∧
    gfpSelChange (false, false, true) true = some (true, false, true) ∧
    gfpNetCode false false false t ≠ gfpNetCode true false true t := by
  refine ⟨(gfpg_frozen_stale pA pB hA hB a1 false a2 true n false false true t false false false rfl).1,
    rfl, ?_⟩
  intro h
  have h' : Tree.fork (.fork (r15NetTest false) (.fork (r15NetTest false) (r15NetTest false))) (Tree.num t) =
      Tree.fork (.fork (r15NetTest true) (.fork (r15NetTest false) (r15NetTest true))) (Tree.num t) := h
  injection h' with h1 _
  injection h1 with h2 _
  exact gfp_test_ne h2

/-- The gate refuses the same stale input before any round: peers and
network are returned unchanged. No peer validity is needed. -/
theorem gfpg_gate_refuses_stale (pA pB : gnpSignalPeer) (a1 b1 a2 b2 : Bool) (n : Nat) (N : Tree) :
    ∃ c k d, d ≤ 2 ∧
      Tree.EvalC gfpgPreflight (gfpgStaleInput pA pB a1 b1 a2 b2 n) (Tree.num k) c ∧
      Tree.EvalC gfpgGate (.fork (gfpgStaleInput pA pB a1 b1 a2 b2 n) N)
        (.stem (.fork (gfpgStaleInput pA pB a1 b1 a2 b2 n) N)) (c + d + 13) :=
  gfpg_gate_underfunded pA pB a1 b1 [(a2, b2)] 1 (n + 3) N (Or.inl (by simp))

end Gat
end TreeCalculus
