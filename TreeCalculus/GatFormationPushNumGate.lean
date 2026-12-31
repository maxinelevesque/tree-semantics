/-
# N5 lane 2: an executed numeral check on both allowance fields before the Gate

Addresses gate review R1 findings G1 and G4 with a DISTINCT program
`gfpnNumGate`. The compiled `gfpgGate` is unchanged and runs unmodified
inside it.

## G1: what was wrong

The frozen Gate preflight reads allowance counters structurally: any
`stem (stem u)` counts as "at least two". A non-numeral field therefore
passes. `gfpn_g1_preflight_passes` proves this. With A's field
`stem (fork leaf leaf)` and B's field `num (n+1)`, the request list
`[gfpReq a b]` passes the executed preflight, and `gfpn_g1_gate_selects_core`
shows that the Gate's dispatcher then selects `gfpgCore`, the frozen session.
What that session does on a non-numeral allowance is not characterized here.

## The program

On `fork X N`, with `X = fork (fork PA PB) L` and peer records of the shape
`fork (fork m field) r`:
1. The compiled `gfpProbe` extracts both allowance fields.
2. `gfpnIsNum` runs on EACH field. It is an executed recursive recognizer
   (a self-applying loop, no table): `num n` gives `tt`, and every other tree
   gives `leaf`. Every tree is either `num n` or `stem^k (fork a b)`
   (`gfpn_tree_cases`); the two forms are disjoint (`gfpn_num_ne_spine`), and
   the exact counts are `40n+18` and `40k+20`.
3. An executed dispatcher acts on the two results:
   - `(tt, tt)` runs the UNCHANGED `gfpgGate` on the same input;
   - anything else selects the program `leaf`, so the output is
     `stem (fork X N)`: the input byte-for-byte, with no session run. This is
     the same tag the Gate uses for refusal before the session.

## Evidence

- `gfpn_pass` / `gfpn_lift`: on numeral fields, the output is exactly the
  Gate's output, at count `gate + 40·tA + 40·tB + 123`. `gfpn_lift_eval` is
  the same statement for `Eval`.
- `gfpn_refuse_left` / `gfpn_refuse_right` give exact refusal counts.
  `gfpn_numgate_rejects` covers ANY field trees in which a field is not a
  numeral.
- `gfpn_g1_numgate_refuses`: the G1 counterexample is refused, with exact
  count `40(n+1)+164`.
- `gfpn_numgate_success_agrees` and `gfpn_numgate_refuses_stale`: the Gate
  results carry over.

## G4: classification and the malformed tail

- `gfpn_gate_classify`: for valid peers, any token counts, ANY raw list
  `encEnv ts` and ANY canonical network `gfpNetCode f0 f1 f2 t`, the frozen
  `gfpgGate` has exactly one of three outcomes:
  - refusal before the session (`gfpgPreSpec = none`);
  - success, equal to the frozen `gfpFormRepair`;
  - repair refusal, with the original network retained.
- `gfpn_gate_stem_tail`: a `stem` tail after any number of cons cells is
  refused, with the input returned verbatim. This composes the frozen loop's
  malformed branch with the preflight rounds.
- `gfpn_list_cases`: every tree in the list slot is an `encEnv` list or a
  spine with a `stem` tail, so together these cover every list-slot tree.

## Boundaries (not claimed)

- The numeral check validates two allowance FIELDS only. It does not validate
  peer records, certificates, histories, metadata or provenance. On the pass
  path, the success and repair-refusal contracts still ASSUME
  `gnpSignalPeerValid` for both peers.
- Inputs whose peers lack the `fork (fork m field) r` shape are not
  characterized here.
- No authentication or replay protection. The selection still trusts the
  current checker (G2 is unchanged).
- Canonical triangle and precomputed table; non-canonical networks are not
  classified.
- Success counts are existential, as in the Gate. EvalC is not physical cost.
- Theorems state outputs and counts of the exhibited derivations, not
  whole-run event traces.

Imports only the compiled Gate. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushGate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## An executed numeral recognizer, total on raw trees -/

def gfpnKT : Tree := .fork .leaf Tree.tt

def gfpnPred1 : Tree := .fork (.fork .leaf Tree.idT) .leaf

theorem gfpn_pred1 (u : Tree) : Tree.EvalC gfpnPred1 (.stem u) u 5 :=
  Tree.EvalC.tstem (gtiI_run u)

/-- On `fork self (stem u)`: apply `self` to `fork self u`. -/
def gfpnRecur : Tree :=
  .fork (.stem Tree.fstT) (gnpPairPrograms Tree.fstT (gfbComp gfpnPred1 Tree.sndT))

/-- `leaf` → constant `tt`; `stem` → recurse; `fork` → constant `leaf`. -/
def gfpnDisp : Tree := .fork (.fork gfpnKT (.fork .leaf gfpnRecur)) (.fork .leaf (.fork .leaf gfpgKL))

/-- Input `fork self t`. -/
def gfpnBody : Tree := .fork (.stem (gfbComp gfpnDisp Tree.sndT)) Tree.idT

def gfpnIsNum : Tree := gfbComp gfpnBody (.stem gfpnBody)

theorem gfpn_body_leaf : Tree.EvalC gfpnBody (.fork gfpnBody .leaf) Tree.tt 15 := by
  have hd : Tree.EvalC gfpnDisp .leaf gfpnKT 1 :=
    Tree.EvalC.tleaf gfpnKT (.fork .leaf gfpnRecur) (.fork .leaf (.fork .leaf gfpgKL))
  exact (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd gfpnBody .leaf) hd)
    (gtiI_run (.fork gfpnBody .leaf)) (Tree.EvalC.k Tree.tt (.fork gfpnBody .leaf))).cast (by omega)

theorem gfpn_body_fork (a b : Tree) : Tree.EvalC gfpnBody (.fork gfpnBody (.fork a b)) .leaf 17 := by
  have hd : Tree.EvalC gfpnDisp (.fork a b) gfpgKL 3 :=
    Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf gfpgKL) a) (Tree.EvalC.k gfpgKL b)
  exact (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd gfpnBody (.fork a b)) hd)
    (gtiI_run (.fork gfpnBody (.fork a b))) (gfpg_kl (.fork gfpnBody (.fork a b)))).cast (by omega)

theorem gfpn_body_stem {u r : Tree} {c : Nat} (h : Tree.EvalC gfpnBody (.fork gfpnBody u) r c) :
    Tree.EvalC gfpnBody (.fork gfpnBody (.stem u)) r (c + 40) := by
  have hd : Tree.EvalC gfpnDisp (.stem u) gfpnRecur 2 := Tree.EvalC.tstem (Tree.EvalC.k gfpnRecur u)
  have hnew : Tree.EvalC (gnpPairPrograms Tree.fstT (gfbComp gfpnPred1 Tree.sndT))
      (.fork gfpnBody (.stem u)) (.fork gfpnBody u) 21 :=
    (gnpPairPrograms_exec (Tree.gcFst gfpnBody (.stem u))
      (r15NetCompose_cost (Tree.gcSnd gfpnBody (.stem u)) (gfpn_pred1 u))).cast (by omega)
  have hrec : Tree.EvalC gfpnRecur (.fork gfpnBody (.stem u)) r (c + 25) :=
    (Tree.EvalC.s (Tree.gcFst gfpnBody (.stem u)) hnew h).cast (by omega)
  exact (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd gfpnBody (.stem u)) hd)
    (gtiI_run (.fork gfpnBody (.stem u))) hrec).cast (by omega)

theorem gfpn_body_num (n : Nat) : Tree.EvalC gfpnBody (.fork gfpnBody (Tree.num n)) Tree.tt (40 * n + 15) := by
  induction n with
  | zero => exact gfpn_body_leaf.cast (by omega)
  | succ n ih => exact (gfpn_body_stem ih).cast (by omega)

/-- `stem^k t`. -/
def gfpnStems : Nat → Tree → Tree
  | 0, t => t
  | k + 1, t => .stem (gfpnStems k t)

theorem gfpn_body_spine (k : Nat) (a b : Tree) :
    Tree.EvalC gfpnBody (.fork gfpnBody (gfpnStems k (.fork a b))) .leaf (40 * k + 17) := by
  induction k with
  | zero => exact (gfpn_body_fork a b).cast (by omega)
  | succ k ih => exact (gfpn_body_stem ih).cast (by omega)

theorem gfpn_is_num (n : Nat) : Tree.EvalC gfpnIsNum (Tree.num n) Tree.tt (40 * n + 18) :=
  (r15NetCompose_cost (Tree.EvalC.stem gfpnBody (Tree.num n)) (gfpn_body_num n)).cast (by omega)

theorem gfpn_is_not_num (k : Nat) (a b : Tree) :
    Tree.EvalC gfpnIsNum (gfpnStems k (.fork a b)) .leaf (40 * k + 20) :=
  (r15NetCompose_cost (Tree.EvalC.stem gfpnBody (gfpnStems k (.fork a b))) (gfpn_body_spine k a b)).cast
    (by omega)

/-- Every tree is a numeral or a stem chain over a fork. -/
theorem gfpn_tree_cases (t : Tree) :
    (∃ n, t = Tree.num n) ∨ ∃ k a b, t = gfpnStems k (.fork a b) := by
  induction t with
  | leaf => exact Or.inl ⟨0, rfl⟩
  | stem u ih =>
    rcases ih with ⟨n, rfl⟩ | ⟨k, a, b, rfl⟩
    · exact Or.inl ⟨n + 1, rfl⟩
    · exact Or.inr ⟨k + 1, a, b, rfl⟩
  | fork a b _ _ => exact Or.inr ⟨0, a, b, rfl⟩

theorem gfpn_num_ne_spine (k : Nat) : ∀ (n : Nat) (a b : Tree), Tree.num n ≠ gfpnStems k (.fork a b) := by
  induction k with
  | zero => intro n a b; exact gfpg_num_ne_fork n a b
  | succ k ih =>
    intro n a b h
    cases n with
    | zero =>
      change Tree.leaf = Tree.stem (gfpnStems k (.fork a b)) at h
      cases h
    | succ n =>
      change Tree.stem (Tree.num n) = Tree.stem (gfpnStems k (.fork a b)) at h
      injection h with h'
      exact ih n a b h'

theorem gfpn_is_num_total (t : Tree) : ∃ q c, Tree.EvalC gfpnIsNum t q c := by
  rcases gfpn_tree_cases t with ⟨n, rfl⟩ | ⟨k, a, b, rfl⟩
  · exact ⟨_, _, gfpn_is_num n⟩
  · exact ⟨_, _, gfpn_is_not_num k a b⟩

/-! ## The numeral-checked gate (the compiled Gate runs unchanged inside) -/

def gfpnCheck : Tree := gnpPairPrograms (gfbComp gfpnIsNum Tree.fstT) (gfbComp gfpnIsNum Tree.sndT)

def gfpnQ1 : Tree := .fork (.fork gfpgGate (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf))

def gfpnQ : Tree := .fork (.fork .leaf gfpnQ1) (.fork .leaf (.fork .leaf .leaf))

def gfpnX1 : Tree :=
  .fork (.fork gfpnQ (.fork .leaf (.fork .leaf .leaf))) (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))

/-- On `fork qA qB`: `(tt, tt)` selects `gfpgGate`; otherwise the program `leaf`. -/
def gfpnNumDisp : Tree :=
  .fork (.fork .leaf .leaf)
    (.fork (.fork (.fork .leaf .leaf) gfpnX1) (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))

def gfpnNumGate : Tree :=
  .fork (.stem (gfbComp gfpnNumDisp (gfbComp gfpnCheck (gfbComp gfpProbe Tree.fstT)))) Tree.idT

theorem gfpn_disp_pass : Tree.EvalC gfpnNumDisp (.fork Tree.tt Tree.tt) gfpgGate 5 :=
  Tree.EvalC.tfork
    (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpnQ (.fork .leaf (.fork .leaf .leaf))
      (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))
    (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpgGate (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf))))

theorem gfpn_disp_left (q : Tree) : Tree.EvalC gfpnNumDisp (.fork .leaf q) .leaf 3 :=
  Tree.EvalC.tfork
    (Tree.EvalC.tleaf (.fork .leaf .leaf) gfpnX1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))
    (Tree.EvalC.k .leaf q)

theorem gfpn_disp_right : Tree.EvalC gfpnNumDisp (.fork Tree.tt .leaf) .leaf 4 :=
  Tree.EvalC.tfork
    (Tree.EvalC.tstem (Tree.EvalC.tleaf gfpnQ (.fork .leaf (.fork .leaf .leaf))
      (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))
    (Tree.EvalC.tleaf .leaf gfpnQ1 (.fork .leaf (.fork .leaf .leaf)))

/-- Agreement on numeral fields: exactly the Gate's output, at the Gate's
count plus the recognizer runs and fixed overhead. -/
theorem gfpn_pass {mA rA mB rB L N R : Tree} {tA tB k : Nat}
    (hg : Tree.EvalC gfpgGate
      (.fork (.fork (.fork (.fork (.fork mA (Tree.num tA)) rA) (.fork (.fork mB (Tree.num tB)) rB)) L) N) R k) :
    Tree.EvalC gfpnNumGate
      (.fork (.fork (.fork (.fork (.fork mA (Tree.num tA)) rA) (.fork (.fork mB (Tree.num tB)) rB)) L) N) R
      (40 * tA + 40 * tB + k + 123) := by
  have hp := r15NetCompose_cost (Tree.gcFst _ N) (gfp_probe_exec mA rA mB rB (Tree.num tA) (Tree.num tB) L)
  have hc := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (Tree.num tA) (Tree.num tB)) (gfpn_is_num tA))
    (r15NetCompose_cost (Tree.gcSnd (Tree.num tA) (Tree.num tB)) (gfpn_is_num tB))
  exact (Tree.EvalC.s (r15NetCompose_cost (r15NetCompose_cost hp hc) gfpn_disp_pass)
    (gtiI_run _) hg).cast (by omega)

/-- Field A is not a numeral: refused, input returned verbatim. -/
theorem gfpn_refuse_left {mA rA mB rB L N fA fB qB : Tree} {cA cB : Nat}
    (hA : Tree.EvalC gfpnIsNum fA .leaf cA) (hB : Tree.EvalC gfpnIsNum fB qB cB) :
    Tree.EvalC gfpnNumGate
      (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N)
      (.stem (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N))
      (cA + cB + 86) := by
  have hp := r15NetCompose_cost (Tree.gcFst _ N) (gfp_probe_exec mA rA mB rB fA fB L)
  have hc := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst fA fB) hA)
    (r15NetCompose_cost (Tree.gcSnd fA fB) hB)
  exact (Tree.EvalC.s (r15NetCompose_cost (r15NetCompose_cost hp hc) (gfpn_disp_left qB))
    (gtiI_run _) (Tree.EvalC.leaf _)).cast (by omega)

/-- Field A is a numeral, field B is not: refused, input returned verbatim. -/
theorem gfpn_refuse_right {mA rA mB rB L N fA fB : Tree} {cA cB : Nat}
    (hA : Tree.EvalC gfpnIsNum fA Tree.tt cA) (hB : Tree.EvalC gfpnIsNum fB .leaf cB) :
    Tree.EvalC gfpnNumGate
      (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N)
      (.stem (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N))
      (cA + cB + 87) := by
  have hp := r15NetCompose_cost (Tree.gcFst _ N) (gfp_probe_exec mA rA mB rB fA fB L)
  have hc := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst fA fB) hA)
    (r15NetCompose_cost (Tree.gcSnd fA fB) hB)
  exact (Tree.EvalC.s (r15NetCompose_cost (r15NetCompose_cost hp hc) gfpn_disp_right)
    (gtiI_run _) (Tree.EvalC.leaf _)).cast (by omega)

/-- ANY field trees in which a field is not a numeral are refused before
the Gate, with the input returned verbatim. -/
theorem gfpn_numgate_rejects (mA rA mB rB L N fA fB : Tree)
    (h : (∀ n, fA ≠ Tree.num n) ∨ (∀ n, fB ≠ Tree.num n)) :
    ∃ c, Tree.EvalC gfpnNumGate
      (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N)
      (.stem (.fork (.fork (.fork (.fork (.fork mA fA) rA) (.fork (.fork mB fB) rB)) L) N)) c := by
  rcases gfpn_tree_cases fA with ⟨nA, rfl⟩ | ⟨kA, a, b, rfl⟩
  · rcases gfpn_tree_cases fB with ⟨nB, rfl⟩ | ⟨kB, a', b', rfl⟩
    · rcases h with h | h
      · exact absurd rfl (h nA)
      · exact absurd rfl (h nB)
    · exact ⟨_, gfpn_refuse_right (gfpn_is_num nA) (gfpn_is_not_num kB a' b')⟩
  · obtain ⟨q, c, hB⟩ := gfpn_is_num_total fB
    exact ⟨_, gfpn_refuse_left (gfpn_is_not_num kA a b) hB⟩

theorem gfpn_lift {PA PB L N R : Tree} {tA tB k : Nat} (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (hg : Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) L) N) R k) :
    Tree.EvalC gfpnNumGate (.fork (.fork (.fork PA PB) L) N) R (40 * tA + 40 * tB + k + 123) := by
  unfold gfpgTok at hA hB
  obtain ⟨mA, rA, rfl⟩ := hA
  obtain ⟨mB, rB, rfl⟩ := hB
  exact gfpn_pass hg

theorem gfpn_lift_eval {PA PB L N R : Tree} {tA tB : Nat} (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (hg : Tree.Eval gfpgGate (.fork (.fork (.fork PA PB) L) N) R) :
    Tree.Eval gfpnNumGate (.fork (.fork (.fork PA PB) L) N) R := by
  obtain ⟨k, hk⟩ := Tree.Eval.cost hg
  exact (gfpn_lift hA hB hk).eval

/-! ## G1: the concrete non-numeral route -/

theorem gfpn_pred2_gen (u : Tree) : Tree.EvalC gfpgPred2 (.stem (.stem u)) u 6 :=
  Tree.EvalC.tstem (Tree.EvalC.tstem (gtiI_run u))

theorem gfpn_debit_gen (u v : Tree) :
    Tree.EvalC gfpgDebit (.fork (.stem (.stem u)) (.stem (.stem v))) (.fork u v) 30 :=
  (gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (.stem (.stem u)) (.stem (.stem v))) (gfpn_pred2_gen u))
    (r15NetCompose_cost (Tree.gcSnd (.stem (.stem u)) (.stem (.stem v))) (gfpn_pred2_gen v))).cast (by omega)

theorem gfpn_budget_gen (u v : Tree) :
    Tree.EvalC gfpgBudget (.fork (.stem (.stem u)) (.stem (.stem v))) (.fork u v) 42 :=
  (Tree.EvalC.s (gfp_selector_yes gfpgDebit u v) (gtiI_run (.fork (.stem (.stem u)) (.stem (.stem v))))
    (gfpn_debit_gen u v)).cast (by omega)

/-- A's allowance field is `stem (fork leaf leaf)`, not a numeral. -/
def gfpnG1Input (mA rA mB rB : Tree) (a b : Bool) (n : Nat) : Tree :=
  .fork (.fork (.fork (.fork mA (.stem (.fork .leaf .leaf))) rA) (.fork (.fork mB (Tree.num (n + 1))) rB))
    (Tree.encEnv [gfpReq a b])

/-- G1 regression: the frozen Gate preflight PASSES on the non-numeral field. -/
theorem gfpn_g1_preflight_passes (mA rA mB rB : Tree) (a b : Bool) (n : Nat) :
    Tree.EvalC gfpgPreflight (gfpnG1Input mA rA mB rB a b n) (.fork (.fork .leaf .leaf) (Tree.num n))
      (r15NetTableW gfpReqRows (gfpReq a b) + 237) := by
  have hp := gfp_probe_exec mA rA mB rB (.stem (.fork .leaf .leaf)) (Tree.num (n + 1))
    (Tree.encEnv [gfpReq a b])
  have hi : Tree.EvalC gfpgPreInit (.fork (.stem (.fork .leaf .leaf)) (Tree.num (n + 1)))
      (.fork (.stem (.stem (.fork .leaf .leaf))) (.stem (.stem (Tree.num n)))) 20 :=
    (gnpPairPrograms_exec
      (r15NetCompose_cost (Tree.gcFst (.stem (.fork .leaf .leaf)) (Tree.num (n + 1)))
        (Tree.EvalC.leaf (.stem (.fork .leaf .leaf))))
      (r15NetCompose_cost (Tree.gcSnd (.stem (.fork .leaf .leaf)) (Tree.num (n + 1)))
        (Tree.EvalC.leaf (Tree.num (n + 1))))).cast (by omega)
  have hR := gfpg_pre_round_accept a b (gfpg_step_fork (gfpn_budget_gen (.fork .leaf .leaf) (Tree.num n)))
  have hl := gfp_loop_exec (gfpSession.nil (R := gfpgPreRound) (.fork (.fork .leaf .leaf) (Tree.num n)))
  exact (gfpg_pre_first_run (r15NetCompose_cost hp hi) (gfpg_get_first_cons _ _ _) hR
    (gfpg_get_rest_cons _ _ _) hl).cast (by omega)

/-- G1 regression: the frozen Gate's dispatcher then selects the core. -/
theorem gfpn_g1_gate_selects_core (mA rA mB rB : Tree) (a b : Bool) (n : Nat) (N : Tree) :
    Tree.EvalC (gfbComp gfpgGateDisp (gfbComp gfpgPreflight Tree.fstT))
      (.fork (gfpnG1Input mA rA mB rB a b n) N) gfpgCore (r15NetTableW gfpReqRows (gfpReq a b) + 247) :=
  (r15NetCompose_cost
    (r15NetCompose_cost (Tree.gcFst (gfpnG1Input mA rA mB rB a b n) N)
      (gfpn_g1_preflight_passes mA rA mB rB a b n))
    (gfpg_gate_disp_fork (.fork .leaf .leaf) (Tree.num n))).cast (by omega)

/-- The numeral-checked gate refuses the same input before the Gate. -/
theorem gfpn_g1_numgate_refuses (mA rA mB rB : Tree) (a b : Bool) (n : Nat) (N : Tree) :
    Tree.EvalC gfpnNumGate (.fork (gfpnG1Input mA rA mB rB a b n) N)
      (.stem (.fork (gfpnG1Input mA rA mB rB a b n) N)) (40 * (n + 1) + 164) :=
  (gfpn_refuse_left (mA := mA) (rA := rA) (mB := mB) (rB := rB) (L := Tree.encEnv [gfpReq a b]) (N := N)
    (gfpn_is_not_num 1 .leaf .leaf) (gfpn_is_num (n + 1))).cast (by omega)

/-! ## Carried Gate results -/

theorem gfpn_numgate_success_agrees (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2)) :
    Tree.Eval gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    Tree.Eval gfpnNumGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) := by
  obtain ⟨hf, hg⟩ := gfpg_gate_success_agrees pA pB hA hB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel
  exact ⟨hf, gfpn_lift_eval (gfpg_peer_tok (m + 2 * rs.length + 1) pA)
    (gfpg_peer_tok (n + 2 * rs.length + 1) pB) hg⟩

theorem gfpn_numgate_refuses_stale (pA pB : gnpSignalPeer) (a1 b1 a2 b2 : Bool) (n : Nat) (N : Tree) :
    ∃ c, Tree.EvalC gfpnNumGate (.fork (gfpgStaleInput pA pB a1 b1 a2 b2 n) N)
      (.stem (.fork (gfpgStaleInput pA pB a1 b1 a2 b2 n) N)) c := by
  obtain ⟨c, k, d, _, _, hg⟩ := gfpg_gate_refuses_stale pA pB a1 b1 a2 b2 n N
  exact ⟨_, gfpn_lift (gfpg_peer_tok 1 pA) (gfpg_peer_tok (n + 3) pB) hg⟩

/-! ## G4: malformed tails, list-slot cases, and an exhaustive classification -/

/-- A cons spine with an arbitrary tail. -/
def gfpnSpine : List Tree → Tree → Tree
  | [], e => e
  | t :: ts, e => .fork t (gfpnSpine ts e)

theorem gfpn_spine_leaf (ts : List Tree) : gfpnSpine ts .leaf = Tree.encEnv ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Tree.fork t (gfpnSpine ts .leaf) = Tree.fork t (Tree.encEnv ts)
    rw [ih]

/-- Every tree in the list slot is an `encEnv` list or a spine with a `stem` tail. -/
theorem gfpn_list_cases (L : Tree) : (∃ ts, L = Tree.encEnv ts) ∨ ∃ ts u, L = gfpnSpine ts (.stem u) := by
  induction L with
  | leaf => exact Or.inl ⟨[], rfl⟩
  | stem u _ => exact Or.inr ⟨[], u, rfl⟩
  | fork a b _ ihb =>
    rcases ihb with ⟨ts, rfl⟩ | ⟨ts, u, rfl⟩
    · exact Or.inl ⟨a :: ts, rfl⟩
    · exact Or.inr ⟨a :: ts, u, rfl⟩

/-- One cons step of the compiled loop body with an ARBITRARY tail. -/
theorem gfpn_loop_body_cons {R s req s' T f : Tree} {n k : Nat}
    (hR : Tree.EvalC R (.fork s req) s' n)
    (ih : Tree.EvalC (gfpLoopBody R) (.fork (gfpLoopBody R) (.fork s' T)) f k) :
    Tree.EvalC (gfpLoopBody R) (.fork (gfpLoopBody R) (.fork s (.fork req T))) f (n + k + 100) := by
  have hz := Tree.gcSnd (gfpLoopBody R) (.fork s (.fork req T))
  have hr : Tree.EvalC gfpLoopGetRest (.fork (gfpLoopBody R) (.fork s (.fork req T))) (.fork req T) 14 :=
    r15NetCompose_cost hz (Tree.gcSnd s (.fork req T))
  have hd : Tree.EvalC (gfpLoopDispatch R) (.fork req T) (gfpLoopRec R) 3 :=
    Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf (gfpLoopRec R)) req) (Tree.EvalC.k (gfpLoopRec R) T)
  have hS : Tree.EvalC gfpLoopDone (.fork (gfpLoopBody R) (.fork s (.fork req T))) s 11 :=
    r15NetCompose_cost hz (Tree.gcFst s (.fork req T))
  have hq : Tree.EvalC gfpLoopGetReq (.fork (gfpLoopBody R) (.fork s (.fork req T))) req 19 :=
    r15NetCompose_cost hr (Tree.gcFst req T)
  have ht : Tree.EvalC gfpLoopGetTail (.fork (gfpLoopBody R) (.fork s (.fork req T))) T 22 :=
    r15NetCompose_cost hr (Tree.gcSnd req T)
  have hround := r15NetCompose_cost (gnpPairPrograms_exec hS hq) hR
  have hinner := gnpPairPrograms_exec hround ht
  have hnew := gnpPairPrograms_exec (Tree.gcFst (gfpLoopBody R) (.fork s (.fork req T))) hinner
  have hrec := Tree.EvalC.s (Tree.gcFst (gfpLoopBody R) (.fork s (.fork req T))) hnew ih
  exact (Tree.EvalC.s (r15NetCompose_cost hr hd)
    (gtiI_run (.fork (gfpLoopBody R) (.fork s (.fork req T)))) hrec).cast (by omega)

theorem gfpn_pre_loop_stem_tail (ts : List Tree) (u : Tree) :
    ∀ (o : Option (Nat × Nat)) (st : Tree), gfpgPreRel o st →
      ∃ k, Tree.EvalC (gfpLoopBody gfpgPreRound)
        (.fork (gfpLoopBody gfpgPreRound) (.fork st (gfpnSpine ts (.stem u)))) .leaf k := by
  induction ts with
  | nil =>
    intro o st _
    exact ⟨24, gfp_loop_body_malformed gfpgPreRound st u⟩
  | cons t ts ih =>
    intro o st h
    obtain ⟨s1, c1, h1, hr1⟩ := gfpg_pre_round_step o st t h
    obtain ⟨k, hk⟩ := ih (gfpgPreNext o t) s1 hr1
    exact ⟨_, gfpn_loop_body_cons h1 hk⟩

/-- A `stem` tail after ANY number of cons cells fails the preflight. -/
theorem gfpn_preflight_stem_tail (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (u : Tree) :
    ∃ c, Tree.EvalC gfpgPreflight (.fork (.fork PA PB) (gfpnSpine ts (.stem u))) .leaf c := by
  cases ts with
  | nil => exact gfpg_preflight_stem_spine PA PB tA tB hA hB u
  | cons t ts =>
    unfold gfpgTok at hA hB
    obtain ⟨mA, rA, rfl⟩ := hA
    obtain ⟨mB, rB, rfl⟩ := hB
    have hp := gfp_probe_exec mA rA mB rB (Tree.num tA) (Tree.num tB) (gfpnSpine (t :: ts) (.stem u))
    have h0 := r15NetCompose_cost hp (gfpg_pre_init tA tB)
    obtain ⟨s1, c1, hR, hrel1⟩ := gfpg_pre_round_step (some (tA + 1, tB + 1))
      (.fork (Tree.num (tA + 1)) (Tree.num (tB + 1))) t ((gfpg_rel_some_iff _ _ _).2 rfl)
    obtain ⟨k, hk⟩ := gfpn_pre_loop_stem_tail ts u _ s1 hrel1
    have hl := r15NetCompose_cost
      (Tree.EvalC.stem (gfpLoopBody gfpgPreRound) (.fork s1 (gfpnSpine ts (.stem u)))) hk
    exact ⟨_, gfpg_pre_first_run h0 (gfpg_get_first_cons _ t (gfpnSpine ts (.stem u))) hR
      (gfpg_get_rest_cons _ t (gfpnSpine ts (.stem u))) hl⟩

theorem gfpn_gate_stem_tail (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (u N : Tree) :
    ∃ c, Tree.EvalC gfpgGate (.fork (.fork (.fork PA PB) (gfpnSpine ts (.stem u))) N)
      (.stem (.fork (.fork (.fork PA PB) (gfpnSpine ts (.stem u))) N)) c := by
  obtain ⟨c, hp⟩ := gfpn_preflight_stem_tail PA PB tA tB hA hB ts u
  obtain ⟨d, _, hg⟩ := gfpg_gate_refuse (N := N) 0 hp
  exact ⟨_, hg⟩

theorem gfpn_numgate_stem_tail (PA PB : Tree) (tA tB : Nat) (hA : gfpgTok PA tA) (hB : gfpgTok PB tB)
    (ts : List Tree) (u N : Tree) :
    ∃ c, Tree.EvalC gfpnNumGate (.fork (.fork (.fork PA PB) (gfpnSpine ts (.stem u))) N)
      (.stem (.fork (.fork (.fork PA PB) (gfpnSpine ts (.stem u))) N)) c := by
  obtain ⟨c, hg⟩ := gfpn_gate_stem_tail PA PB tA tB hA hB ts u N
  exact ⟨_, gfpn_lift hA hB hg⟩

def gfpnIn (pA pB : gnpSignalPeer) (tA tB : Nat) (ts : List Tree) : Tree :=
  .fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (Tree.encEnv ts)

/-- Exhaustive classification of the compiled Gate on valid peers, ANY
allowance counts, ANY raw `encEnv` list and ANY canonical network. -/
theorem gfpn_gate_classify (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (tA tB : Nat) (ts : List Tree) (f0 f1 f2 : Bool) (t : Nat) :
    (gfpgPreSpec tA tB ts = none ∧
      ∃ c, Tree.EvalC gfpgGate (.fork (gfpnIn pA pB tA tB ts) (gfpNetCode f0 f1 f2 t))
        (.stem (.fork (gfpnIn pA pB tA tB ts) (gfpNetCode f0 f1 f2 t))) c) ∨
    (∃ a1 b1 rs m n, ts = gfpReq a1 b1 :: gfpReqs rs ∧ tA = m + 2 * rs.length + 1 ∧
      tB = n + 2 * rs.length + 1 ∧
      ((∃ t' g0 g1 g2, t = t' + 1 ∧
          gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2) ∧
          Tree.Eval gfpFormRepair (.fork (gfpnIn pA pB tA tB ts) (gfpNetCode f0 f1 f2 t))
            (.fork (gfpFRSession pA pB a1 b1 rs m n)
              (.fork (gfpNetCode g0 g1 g2 t') (gfpRealizeOut g0 g1 g2))) ∧
          Tree.Eval gfpgGate (.fork (gfpnIn pA pB tA tB ts) (gfpNetCode f0 f1 f2 t))
            (.fork (gfpFRSession pA pB a1 b1 rs m n)
              (.fork (gfpNetCode g0 g1 g2 t') (gfpRealizeOut g0 g1 g2)))) ∨
       (gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf ∧
          ∃ k, Tree.EvalC gfpgGate (.fork (gfpnIn pA pB tA tB ts) (gfpNetCode f0 f1 f2 t))
            (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)) k))) := by
  cases hs : gfpgPreSpec tA tB ts with
  | none =>
    obtain ⟨c, k, d, _, _, hg⟩ := gfpg_gate_refuses_of_spec _ _ tA tB (gfpg_peer_tok tA pA)
      (gfpg_peer_tok tB pB) ts (gfpNetCode f0 f1 f2 t) hs
    exact Or.inl ⟨by first | exact hs | rfl, _, hg⟩
  | some p =>
    obtain ⟨a1, b1, rs, hts, h1, h2, _⟩ := gfpg_pre_spec_sound tA tB ts p hs
    obtain ⟨m, rfl⟩ : ∃ m, tA = m + 2 * rs.length + 1 := ⟨tA - (2 * rs.length + 1), by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, tB = n + 2 * rs.length + 1 := ⟨tB - (2 * rs.length + 1), by omega⟩
    subst hts
    refine Or.inr ⟨a1, b1, rs, m, n, rfl, rfl, rfl, ?_⟩
    cases t with
    | zero =>
      have hout := gfp_out_exhausted f0 f1 f2 (gfpLastPair (a1, b1) rs).2
      obtain ⟨_, _, _, _, _, _, _, _, hg⟩ :=
        gfpg_gate_repair_refused pA pB hA hB a1 b1 rs m n f0 f1 f2 0 hout
      exact Or.inr ⟨hout, _, hg⟩
    | succ t' =>
      cases hsc : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 with
      | none =>
        have hout := gfp_out_not_admitted f0 f1 f2 (gfpLastPair (a1, b1) rs).2 t' hsc
        obtain ⟨_, _, _, _, _, _, _, _, hg⟩ :=
          gfpg_gate_repair_refused pA pB hA hB a1 b1 rs m n f0 f1 f2 (t' + 1) hout
        exact Or.inr ⟨hout, _, hg⟩
      | some g =>
        obtain ⟨g0, g1, g2⟩ := g
        obtain ⟨hf, hg⟩ := gfpg_gate_success_agrees pA pB hA hB a1 b1 rs m n f0 f1 f2 t' g0 g1 g2 hsc
        exact Or.inl ⟨t', g0, g1, g2, rfl, by first | exact hsc | rfl, hf, hg⟩

end Gat
end TreeCalculus
