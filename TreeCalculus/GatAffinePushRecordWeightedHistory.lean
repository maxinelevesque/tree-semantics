/-
UNCOMPILED N2 push-wave draft (StatusHistory review SH2; PV2/SB5/QC2: the bound
on the same exact-history run, constructively). No local Lean/lake was run; no
remote check. Imports ONLY the reviewed, targeted-compiled
`GatAffinePushRecordStatusHistory` (and its reviewed closure); changes no prior
byte and no FO body. One new layer.

# Weighted exact-history runs, without the choice-dependent scheduler lemma

Same frozen program `garProg ++ r15APIVQ`, trees `r15APIVGuardPipe` and
`r15APIVGuardSolveCheck`, input tree `I = x.encode`, original solver and verifier.

* Weighted copies of the actual F12/F15/F16/F17/F26 runs that RETURN the exact
  host states (`r15APPVRecv`, `r15APPVRound`, `r15APPVIter`) AND the exact host
  status history (`r15APHSRecvLog`, `r15APHSPeerLog`, `r15APHSHist`) and KEEP the
  frozen weights: `r15APWHRecvLog_run` (`≤ |ws|·r15APCGRecvX + 1000`),
  `r15APWHRound_run` (`≤ r15APCGRoundC`), `r15APWHAllRound_run`,
  `r15APWHSched_run` (`≤ r15APCGSchedC`, `HistB ≤ r15APCGHistC`), `r15APWHPipe`
  (`≤ r15APCGPipeC x.n x.m x.K (size x.encode)`). The witnesses are the explicit
  host functions; the per-round per-peer results that `r15APCGSched` picked with
  `Classical.axiomOfChoice` are here `r15APPVRound L ins` and its logs.
* The recognizer F32 is bound directly by RecognizerCost's weighted
  `r15APQCInput_run`; the guard F33 is composed here (`garCCS`/`garCCL`).
* `r15APWHGuard_run`: on `x.WF`, the guard's actual run on `x.encode` returns
  exactly `r15APWHOut x` (the selector's output on the final held lists and the
  exact history), with `M ≤ r15APQCRecB (size) + r15APCGPipeC x.n x.m x.K (size) +
  1000`, and StatusHistory's classification `r15APHSClass`.
* `r15APWHGuard_every`, `r15APWHWrap_every`: for EVERY tree, a unique result and
  count, `≤ r15APQCRecB s + r15APCGGuardC s + 18` (guard) / `≤ r15APQCRecB s +
  r15APCGWrapC s` (wrapper), linear on rejected trees, the finer dimension bound
  and the exact output and classification on accepted trees; the wrapper composes
  the ORIGINAL solver and verifier on the same `(G, b)`. These are proved WITHOUT
  `r15APCGSched`, `r15APCGPipe`, `r15APCGGuard*_accepted`, `r15APBR*` or any
  `r15APQC*/r15APPV*/r15APHS*` every-tree theorem.
* Controls (actual runs, outputs by `decide` on the exact output): the conflict
  input of StatusHistory with its selected list passing cover (precedence:
  history refused, cover `true`, output `leaf`); a learning input whose selected
  peer initially lacks a record that appears in the actual selected output; a
  history-`true`, cover-`false` refusal.

Scope. Static reading only: no term of this file or of the chain it calls names
`Classical`, `choose` or `noncomputable` (the only source uses of
`Classical.axiomOfChoice` in the owned stack, `r15APCGSched` and
`r15APBRSched_any`, are not referenced). The shared foundation files
(`Programs`, `Kleene`, `GatTree`, …) contain `Classical` terms elsewhere, and the
`simp`/`omega`/`decide` footprint is unaudited; no axiom-clearance claim without a
separate `#print axioms` diagnostic. Loose EvalC upper bounds in unary node count,
not count equalities, not physical cost. No emitted refusal reason, no event
trace, no delivery completeness or global agreement, no authenticity, `K` policy,
`hconn` or funding.
-/
import TreeCalculus.GatAffinePushRecordStatusHistory

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-- The guard's exact output on a well-formed input: the selector on the final
held lists with the exact history. -/
abbrev r15APWHOut (x : r15APIVRaw) : Tree :=
  r15APRSelectSpec x.n x.m x.v (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n)
    (r15APHSHistX x)

/-! ## Weighted runs with exact states and history -/

theorem r15APWH_logSize (L : Nat → List r15APRRec) : ∀ (ws : List Nat) (Rv : List r15APRRec),
    Tree.size (r15APHSLogTree (r15APHSRecvLog L Rv ws)) ≤ 5 * ws.length + 1
  | [], _ => by
    show 1 ≤ 5 * 0 + 1
    omega
  | w :: ws, Rv => by
    have ih := r15APWH_logSize L ws (r15APPVStep Rv (L w))
    have e : Tree.size (r15APHSLogTree (r15APHSRecvLog L Rv (w :: ws))) =
        Tree.size (Tree.num (r15APHSStat Rv (L w))) +
          Tree.size (r15APHSLogTree (r15APHSRecvLog L (r15APPVStep Rv (L w)) ws)) + 1 := rfl
    have hn := r15APRSize_num (r15APHSStat Rv (L w))
    have h13 := r15APHS_stat13 Rv (L w)
    rw [e, List.length_cons]
    omega

theorem r15APWHRecvLog_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m v : Nat) (hv : v < n)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec, r15APCGOk n m Rv →
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRState v Rv) (r15APRTList (ws.map (fun w => r15APRMsg w v (L w))))]
      r15APRRecvLogF
      (.fork (r15APRState v (r15APPVRecv L Rv ws)) (r15APHSLogTree (r15APHSRecvLog L Rv ws))) k N ∧
      N ≤ ws.length * r15APCGRecvX n m + 1000
  | [], _, Rv, _ => by
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_nil Q (r15APRState v Rv)
    refine ⟨k, N, h, ?_⟩
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | w :: ws, hw, Rv, hRv => by
    have hwn : w < n := hw w List.mem_cons_self
    have hLw := hL w hwn
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRecv_accepted Q HL.base v Rv (Tree.num w) (L w) hLw.1
    have hS1 := r15APCG_okSize hLw
    have hS2 := r15APCG_okSize hRv
    rw [r15APHS_recvOut] at h1
    have h1' : Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) (r15APRMsg w v (L w))]
        r15APRRecvF (.fork (Tree.num (r15APHSStat Rv (L w)))
          (r15APRState v (r15APPVStep Rv (L w)))) k1 N1 := h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APWHRecvLog_run Q HL n m v hv L hL ws
      (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (r15APPVStep Rv (L w)) (r15APPVStep_ok hRv hLw)
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_cons Q HL h1' h2
    have hX : r15APCGRecvX n m = 3000 * n + 27000 * r15APCGH n m + 9000 := rfl
    have hm : (ws.length + 1) * r15APCGRecvX n m =
        ws.length * r15APCGRecvX n m + r15APCGRecvX n m := Nat.succ_mul _ _
    refine ⟨k, N, h, ?_⟩
    rw [List.length_cons]
    omega

theorem r15APWHRound_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m D : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) (hD : ∀ v, (ins v).length ≤ D) (v : Nat) (hv : v < n) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList ((ins v).map Tree.num))] r15APRRoundF
      (.fork (r15APRState v (r15APPVRound L ins v)) (r15APHSLogTree (r15APHSPeerLog L ins v))) k N ∧
      N ≤ r15APCGRoundC n m D := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRNth_run Q HL v
    (r15APRStates (fun u => r15APRState u (L u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRDeliver_run Q HL L n v (ins v) (hins v)
  obtain ⟨k3, N3, h3, hN3⟩ := r15APWHRecvLog_run Q HL n m v hv L hL (ins v) (hins v) (L v) (hL v hv)
  obtain ⟨k, N, h, hN⟩ := r15APRRound_comp Q HL h1 h2 h3
  have m1 : (ins v).length * (2000 * n + 8000) ≤ D * (2000 * n + 8000) :=
    Nat.mul_le_mul_right _ (hD v)
  have m2 : (ins v).length * r15APCGRecvX n m ≤ D * r15APCGRecvX n m :=
    Nat.mul_le_mul_right _ (hD v)
  have e : r15APCGRoundC n m D =
      2000 * n + D * (2000 * n + 8000) + D * r15APCGRecvX n m + 4000 := rfl
  exact ⟨k, N, h, by omega⟩

theorem r15APWHAllRound_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m D : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) (hD : ∀ v, (ins v).length ≤ D) :
    ∀ (cnt lo : Nat), lo + cnt ≤ n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
        (r15APRInboxes ins lo cnt)] r15APRAllRoundF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVRound L ins u)) lo cnt))
        (r15APRTList (r15APRStates (fun u => r15APHSLogTree (r15APHSPeerLog L ins u)) lo cnt))) k N ∧
      N ≤ cnt * (r15APCGRoundC n m D + 4000) + 1000
  | 0, lo, _ => by
    obtain ⟨k, N, h, hN⟩ := r15APRAllRound_nil Q
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
    exact ⟨k, N, h, Nat.le_trans hN (Nat.le_add_left 1000 _)⟩
  | cnt + 1, lo, hc => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APWHRound_run Q HS.base n m D L hL ins hins hD lo (by omega)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APWHAllRound_run Q HS n m D L hL ins hins hD cnt (lo + 1)
      (by omega)
    obtain ⟨k, N, h, hN⟩ := r15APRAllRound_cons Q HS h1 h2
    have hm : (cnt + 1) * (r15APCGRoundC n m D + 4000) =
        cnt * (r15APCGRoundC n m D + 4000) + (r15APCGRoundC n m D + 4000) := Nat.succ_mul _ _
    exact ⟨k, N, h, by omega⟩

/-- **Weighted exact schedule F17, any `K`, no choice**: the states of `K` host
rounds, exactly the host history, weight `≤ r15APCGSchedC`, history
`HistB ≤ r15APCGHistC`. -/
theorem r15APWHSched_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m D : Nat)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) (hD : ∀ v, (ins v).length ≤ D) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), (∀ w, w < n → r15APCGOk n m (L w)) →
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num K) (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n))
        (r15APRInboxes ins 0 n))] r15APRScheduleF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVIter ins K L u)) 0 n))
        (r15APHSHist ins n K L)) k N ∧
      N ≤ r15APCGSchedC n m K D ∧ r15APRHistB (Tree.num n) (r15APHSHist ins n K L) ≤ r15APCGHistC n K D
  | 0, L, _ => by
    obtain ⟨k, N, h, hN⟩ := r15APRSched_zero Q
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (r15APRInboxes ins 0 n)
    have e1 : r15APCGSchedC n m 0 D = 0 * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have e2 : r15APCGHistC n 0 D =
        0 * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have e3 : r15APRHistB (Tree.num n) (r15APHSHist ins n 0 L) = 2000 := rfl
    exact ⟨k, N, h, by omega, by omega⟩
  | K + 1, L, hL => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APWHAllRound_run Q HS n m D L hL ins hins hD n 0 (by omega)
    obtain ⟨k2, N2, h2, hN2, hH⟩ := r15APWHSched_run Q HS n m D ins hins hD K (r15APPVRound L ins)
      (r15APPVRound_ok L hL ins hins)
    obtain ⟨k, N, h, hN⟩ := r15APRSched_succ Q HS h1 h2
    have hlgs : Tree.size (r15APHSRoundTree L ins n) ≤ n * (5 * D + 2) + 1 :=
      r15APPC_states (fun u => r15APHSLogTree (r15APHSPeerLog L ins u)) (5 * D + 2) n
        (fun w _ => by
          show Tree.size (r15APHSLogTree (r15APHSRecvLog L (L w) (ins w))) + 1 ≤ 5 * D + 2
          have h5 := r15APWH_logSize L (ins w) (L w)
          have hDw := hD w
          omega) n 0 (by omega)
    have eH : r15APRHistB (Tree.num n) (r15APHSHist ins n (K + 1) L) =
        3000 * Tree.size (Tree.num n) + 3000 * Tree.size (r15APHSRoundTree L ins n) + 2000 +
          r15APRHistB (Tree.num n) (r15APHSHist ins n K (r15APPVRound L ins)) := rfl
    have hnum := r15APRSize_num n
    have eL : r15APCGLogC n D = n * (5 * D + 2) + 1 := rfl
    have eHC : r15APCGHistC n (K + 1) D =
        (K + 1) * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have eHC' : r15APCGHistC n K D =
        K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) + 2000 := rfl
    have hmH : (K + 1) * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) =
        K * (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) +
          (3000 * (n + 1) + 3000 * r15APCGLogC n D + 2000) := Nat.succ_mul _ _
    have eS : r15APCGSchedC n m (K + 1) D = (K + 1) * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have eS' : r15APCGSchedC n m K D = K * (r15APCGAllC n m D + 4000) + 2000 := rfl
    have hmS : (K + 1) * (r15APCGAllC n m D + 4000) =
        K * (r15APCGAllC n m D + 4000) + (r15APCGAllC n m D + 4000) := Nat.succ_mul _ _
    have eA : r15APCGAllC n m D = n * (r15APCGRoundC n m D + 4000) + 1000 := rfl
    exact ⟨k, N, h, by omega, by omega⟩

/-- **Weighted exact pipeline F26 on `x.encode`**: output `r15APWHOut x`, weight
`≤ r15APCGPipeC x.n x.m x.K (Tree.size x.encode)`. -/
theorem r15APWHPipe (x : r15APIVRaw) (hx : x.WF) :
    ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF (r15APWHOut x) k N ∧
      N ≤ r15APCGPipeC x.n x.m x.K (Tree.size x.encode) := by
  have hL0 := r15APPV_initOk x hx
  have hins' := r15APPV_insOk x hx
  have hOk := (r15APPVFinal_inv x hx).1
  have hrow := r15APCG_rowLen x
  obtain ⟨hv, hR, hI, _, _⟩ := hx
  have V := r15APIVQ_hyp'.base
  have hD' : ∀ v, (x.ins.getD v []).length ≤ Tree.size x.encode := by
    intro v
    rcases r15APCG_getD_or x.ins v [] with h | h
    · exact hrow _ h
    · rw [h]
      exact Nat.zero_le _
  have eS : r15APRTList (r15APIVStatesL 0 x.Rs) =
      r15APRTList (r15APRStates (fun u => r15APRState u (x.Rs.getD u [])) 0 x.n) := by
    have h0 := r15APBR_statesL x.Rs 0
    simp only [Nat.sub_zero] at h0
    rw [h0, hR]
  have eI : r15APIVInsTree x.ins =
      r15APRTList (r15APRStates (fun u => r15APRTList ((x.ins.getD u []).map Tree.num)) 0 x.n) := by
    have h0 := r15APBR_mapStates (fun row : List Nat => r15APRTList (row.map Tree.num)) [] x.ins 0
    simp only [Nat.sub_zero] at h0
    show r15APRTList (x.ins.map (fun row => r15APRTList (row.map Tree.num))) = _
    rw [h0, hI]
  obtain ⟨k1, N1, h1, hN1, hH⟩ := r15APWHSched_run r15APIVQ V.base x.n x.m (Tree.size x.encode)
    (fun i => x.ins.getD i []) hins' hD' x.K (fun u => x.Rs.getD u []) hL0
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u
      (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)
    (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u []))
  obtain ⟨k, N, h, hN⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  have hst := r15APCG_stateSize (n := x.n) (m := x.m)
    (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u [])) hOk
  have eSel : r15APRSelB x.n x.m x.v
      (r15APRStates (fun u => r15APRState u
        (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)
      (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u [])) =
      r15APRHistB (Tree.num x.n)
          (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u [])) +
        5000 * (x.v + 1) +
        9000 * Tree.size (r15APRTList (r15APRStates (fun u => r15APRState u
          (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)) +
        2000 * (x.m + 1) + 6000 := rfl
  have eP : r15APCGPipeC x.n x.m x.K (Tree.size x.encode) =
      r15APCGSchedC x.n x.m x.K (Tree.size x.encode) +
        r15APCGSelC x.n x.m x.K (Tree.size x.encode) + 1000 := rfl
  have eSC : r15APCGSelC x.n x.m x.K (Tree.size x.encode) =
      r15APCGHistC x.n x.K (Tree.size x.encode) + 5000 * x.n +
        9000 * (x.n * (x.n + r15APCGH x.n x.m + 2) + 1) + 2000 * (x.m + 1) + 6000 := rfl
  refine ⟨k, N, ?_, by omega⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-! ## The guard: recognizer bound directly, exact output, classification -/

/-- **Same run, weighted, classified** (`x.WF`): the guard's actual run on
`x.encode` returns exactly `r15APWHOut x`, with
`M ≤ r15APQCRecB (size) + r15APCGPipeC x.n x.m x.K (size) + 1000`. -/
theorem r15APWHGuard_run (x : r15APIVRaw) (hx : x.WF) :
    ∃ M, Tree.EvalC r15APIVGuardPipe x.encode (r15APWHOut x) (M + 18) ∧
      M ≤ r15APQCRecB (Tree.size x.encode) + r15APCGPipeC x.n x.m x.K (Tree.size x.encode) + 1000 ∧
      r15APHSClass x (r15APWHOut x) := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N32, h1, hN32⟩ := r15APQCInput_run r15APIVQ V x.encode
  rw [r15APIVInputT_complete x hx] at h1
  obtain ⟨k2, N26, hp, hN26⟩ := r15APWHPipe x hx
  obtain ⟨k3, M, hg, hM⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APIVGuardF
      (r15APWHOut x) k N ∧ N ≤ N32 + N26 + 1000 :=
    r15APRLe (garCCS h1 V.input (.var rfl) (.call (.var rfl) V.base.pipe hp)) (by omega)
  refine ⟨M, gcEntry_sim V.guard hg, by omega, ?_⟩
  have hOP := r15APPVFinal_inv x hx
  obtain ⟨hv, _, _, _, _⟩ := hx
  have hg' : r15APRGetT (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n) x.v =
      .stem (.fork (Tree.num x.v) (r15APRList (r15APPVFinal x x.v))) := by
    have h0 := r15APRGetT_states (fun u => r15APRState u (r15APPVFinal x u)) x.n 0 x.v hv
    rw [Nat.zero_add] at h0
    exact h0
  rcases r15APHSSelect_cls (n := x.n) (m := x.m) (hist := r15APHSHistX x) hg' with
    ⟨hh, hl⟩ | ⟨hh, hc, hl⟩ | ⟨hh, hc, hs⟩
  · exact Or.inl ⟨hh, hl⟩
  · exact Or.inr (Or.inl ⟨hh, hc, hl⟩)
  · obtain ⟨G, b, hinst, hmem⟩ := r15APPV_cover_records x.n x.m (r15APPVFinal x x.v) hc
    have hNC : r15APHSNoConflict x := (r15APHS_histX_ok x).1 hh
    exact Or.inr (Or.inr ⟨hh, hc, hNC, r15APHS_mergeExact x hNC, G, b,
      hs.trans (congrArg Tree.stem hinst), fun e => hOP.2 x.v hv _ (hmem e)⟩)

/-- Rejected trees: the guard's actual run returns `leaf`, recognizer bound directly. -/
theorem r15APWHGuard_rejected (I : Tree) (h : r15APIVInputT I = false) :
    ∃ M, Tree.EvalC r15APIVGuardPipe I .leaf (M + 18) ∧ M ≤ r15APQCRecB (Tree.size I) + 1000 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N32, h1, hN32⟩ := r15APQCInput_run r15APIVQ V I
  rw [h] at h1
  obtain ⟨k2, M, hg, hM⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVGuardF .leaf k N ∧
      N ≤ N32 + 1000 :=
    r15APRLe (garCCL h1 V.input (.var rfl) .leaf) (by omega)
  exact ⟨M, gcEntry_sim V.guard hg, by omega⟩

/-! ## Wrapper composition with the original solver and verifier -/

theorem r15APWHWrap_leaf {I : Tree} {M : Nat} (hG : Tree.EvalC r15APIVGuardPipe I .leaf (M + 18)) :
    Tree.EvalC r15APIVGuardSolveCheck I .leaf ((M + 18) + 1 + 2) :=
  r15NetCompose_cost (u := M + 18) (v := 1) hG r15APRWc_leaf

theorem r15APWHWrap_stem {I : Tree} {M n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (hG : Tree.EvalC r15APIVGuardPipe I (.stem (r15APInstance G b)) (M + 18)) :
    ∃ c, Tree.EvalC r15APIVGuardSolveCheck I
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt) c ∧
      c ≤ M + r15APSTSolveB n m + r15APPCVerC n m + 100 := by
  obtain ⟨Ns, hs⟩ := r15APSolver_code G b
  obtain ⟨Nv, hv, hNv⟩ := r15APVerifier_solver G b
  have hNs := (r15APSTSolver_unique G b hs).2
  have hV := r15APPC_verC G b
  have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
  have hW := r15APRWc_stem hsc
  have hT : Tree.EvalC r15APIVGuardSolveCheck I
      (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
      ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
    r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG hW
  exact ⟨_, hT, by omega⟩

/-! ## Every tree, constructive bound -/

/-- **The guard on every tree, no choice-dependent lemma**: a unique result and
count; `≤ r15APQCRecB s + r15APCGGuardC s + 18`; on rejected trees `leaf` and
`≤ 20000·s + 21018`; on accepted `I = x.encode` the exact output `r15APWHOut x`,
`≤ r15APQCRecB s + r15APCGPipeC x.n x.m x.K s + 1018`, and the classification. -/
theorem r15APWHGuard_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardPipe I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGGuardC (Tree.size I) + 18 ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf ∧ c ≤ 20000 * Tree.size I + 21018) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ r = r15APWHOut x ∧
        c ≤ r15APQCRecB (Tree.size I) + r15APCGPipeC x.n x.m x.K (Tree.size I) + 1018 ∧
        r15APHSClass x r) := by
  have eR : r15APQCRecB (Tree.size I) = 20000 * Tree.size I + 20000 := rfl
  have eG : r15APCGGuardC (Tree.size I) = r15APCGPipeC (Tree.size I) (Tree.size I)
      (Tree.size I) (Tree.size I) + 1000 := rfl
  cases hI : r15APIVInputT I with
  | false =>
    obtain ⟨M, hG, hM⟩ := r15APWHGuard_rejected I hI
    exact ⟨.leaf, M + 18, hG, by omega, fun h' => h'.det hG, fun _ => ⟨rfl, by omega⟩,
      fun h => absurd h Bool.false_ne_true⟩
  | true =>
    obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
    subst hIx
    obtain ⟨M, hG, hM, hcls⟩ := r15APWHGuard_run x hx
    obtain ⟨hn, hm, hK⟩ := r15APCG_dims x
    have hmono := r15APCG_pipeC_mono (n := x.n) (m := x.m) (K := x.K) (D := Tree.size x.encode)
      (n' := Tree.size x.encode) (m' := Tree.size x.encode) (K' := Tree.size x.encode)
      (D' := Tree.size x.encode) (by omega) (by omega) (by omega) (Nat.le_refl _)
    exact ⟨r15APWHOut x, M + 18, hG, by omega, fun h' => h'.det hG,
      fun h => absurd h.symm Bool.false_ne_true, fun _ => ⟨x, hx, rfl, rfl, by omega, hcls⟩⟩

/-- **The guarded wrapper on every tree, no choice-dependent lemma**: a unique
result and count; `≤ r15APQCRecB s + r15APCGWrapC s`; on rejected trees `leaf` and
`≤ 20000·s + 21021`; on accepted `I = x.encode` the finer bound
`r15APQCRecB s + r15APCGPipeC x.n x.m x.K s + r15APSTSolveB x.n x.m +
r15APPCVerC x.n x.m + 2000` and the classification with the original solver's
witness and the original verifier's `tt` on the same `(G, b)`. -/
theorem r15APWHWrap_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardSolveCheck I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGWrapC (Tree.size I) ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf ∧ c ≤ 20000 * Tree.size I + 21021) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        c ≤ r15APQCRecB (Tree.size I) + r15APCGPipeC x.n x.m x.K (Tree.size I) +
          r15APSTSolveB x.n x.m + r15APPCVerC x.n x.m + 2000 ∧
        r15APHSWClass x r) := by
  have eR : r15APQCRecB (Tree.size I) = 20000 * Tree.size I + 20000 := rfl
  have eG : r15APCGGuardC (Tree.size I) = r15APCGPipeC (Tree.size I) (Tree.size I)
      (Tree.size I) (Tree.size I) + 1000 := rfl
  have eW : r15APCGWrapC (Tree.size I) = r15APCGGuardC (Tree.size I) +
      r15APSTSolveB (Tree.size I) (Tree.size I) + r15APPCVerC (Tree.size I) (Tree.size I) +
        2000 := rfl
  cases hI : r15APIVInputT I with
  | false =>
    obtain ⟨M, hG, hM⟩ := r15APWHGuard_rejected I hI
    have hT := r15APWHWrap_leaf hG
    exact ⟨.leaf, _, hT, by omega, fun h' => h'.det hT, fun _ => ⟨rfl, by omega⟩,
      fun h => absurd h Bool.false_ne_true⟩
  | true =>
    obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
    subst hIx
    obtain ⟨M, hG, hM, hcls⟩ := r15APWHGuard_run x hx
    obtain ⟨hn, hm, hK⟩ := r15APCG_dims x
    have hmono := r15APCG_pipeC_mono (n := x.n) (m := x.m) (K := x.K) (D := Tree.size x.encode)
      (n' := Tree.size x.encode) (m' := Tree.size x.encode) (K' := Tree.size x.encode)
      (D' := Tree.size x.encode) (by omega) (by omega) (by omega) (Nat.le_refl _)
    have hmonoS := r15APSZ_solveB_mono (n := x.n) (m := x.m) (n' := Tree.size x.encode)
      (m' := Tree.size x.encode) (by omega) (by omega)
    have hmonoV := r15APPC_verC_mono (n := x.n) (m := x.m) (n' := Tree.size x.encode)
      (m' := Tree.size x.encode) (by omega) (by omega)
    rcases hcls with ⟨hh, hl⟩ | ⟨hh, hc, hl⟩ | ⟨hh, hc, hNC, hME, G, b, hrG, hP⟩
    · rw [hl] at hG
      have hT := r15APWHWrap_leaf hG
      exact ⟨.leaf, _, hT, by omega, fun h' => h'.det hT, fun h => absurd h.symm Bool.false_ne_true,
        fun _ => ⟨x, hx, rfl, by omega, Or.inl ⟨hh, rfl⟩⟩⟩
    · rw [hl] at hG
      have hT := r15APWHWrap_leaf hG
      exact ⟨.leaf, _, hT, by omega, fun h' => h'.det hT, fun h => absurd h.symm Bool.false_ne_true,
        fun _ => ⟨x, hx, rfl, by omega, Or.inr (Or.inl ⟨hh, hc, rfl⟩)⟩⟩
    · rw [hrG] at hG
      obtain ⟨c, hT, hc'⟩ := r15APWHWrap_stem G b hG
      exact ⟨_, c, hT, by omega, fun h' => h'.det hT, fun h => absurd h.symm Bool.false_ne_true,
        fun _ => ⟨x, hx, rfl, by omega, Or.inr (Or.inr ⟨hh, hc, hNC, hME, G, b, rfl, hP⟩)⟩⟩

/-! ## Controls on actual runs -/

/-- The actual guard run on a well-formed input, its exact output, the
constructive bound, and uniqueness. -/
theorem r15APWH_ctl_run (x : r15APIVRaw) (hx : x.WF) :
    ∃ c, Tree.EvalC r15APIVGuardPipe x.encode (r15APWHOut x) c ∧
      c ≤ r15APQCRecB (Tree.size x.encode) + r15APCGPipeC x.n x.m x.K (Tree.size x.encode) + 1018 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe x.encode r' c' →
        r' = r15APWHOut x ∧ c' = c := by
  obtain ⟨M, hG, hM, _⟩ := r15APWHGuard_run x hx
  exact ⟨M + 18, hG, by omega, fun h' => h'.det hG⟩

/-- **Precedence control** (StatusHistory's conflict input): the selected peer's
final list PASSES the cover check, the exact history is refused, and the actual
guard output is `leaf`. -/
theorem r15APWH_ctl_precedence :
    r15APRHistOkT (Tree.num r15APHSConfRaw.n) (r15APHSHistX r15APHSConfRaw) = false ∧
    r15APRCoverT (Tree.num r15APHSConfRaw.n) .leaf (Tree.num r15APHSConfRaw.m)
      (r15APRList (r15APPVFinal r15APHSConfRaw r15APHSConfRaw.v)) = true ∧
    r15APWHOut r15APHSConfRaw = .leaf ∧
    ∃ c, Tree.EvalC r15APIVGuardPipe r15APHSConfRaw.encode .leaf c ∧
      c ≤ r15APQCRecB (Tree.size r15APHSConfRaw.encode) +
        r15APCGPipeC r15APHSConfRaw.n r15APHSConfRaw.m r15APHSConfRaw.K
          (Tree.size r15APHSConfRaw.encode) + 1018 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe r15APHSConfRaw.encode r' c' →
        r' = .leaf ∧ c' = c := by
  have hs : r15APWHOut r15APHSConfRaw = .leaf := by decide
  obtain ⟨c, hG, hb, hu⟩ := r15APWH_ctl_run r15APHSConfRaw r15APHS_confWF
  rw [hs] at hG hu
  exact ⟨by decide, by decide, hs, c, hG, hb, hu⟩

def r15APWHLearnA : r15APRRec := ⟨0, 0, 1, false⟩
/-- Held initially only by peer 1. -/
def r15APWHLearnC : r15APRRec := ⟨1, 1, 0, true⟩

/-- Learning input: `n = m = 2`, `v = 0`, `K = 1`; peer 0 holds only key 0 and
receives peer 1's key-1 record. -/
def r15APWHLearnRaw : r15APIVRaw :=
  ⟨2, 2, 0, 1, [[r15APWHLearnA], [r15APWHLearnC]], [[1], []]⟩

theorem r15APWH_learnWF : r15APWHLearnRaw.WF := by
  unfold r15APIVRaw.WF
  decide

/-- **Learning control**: the selected peer's INITIAL list lacks `r15APWHLearnC`;
after the actual round it holds it; the exact history is accepted; the actual
guard output is the cover-checked selection containing it. -/
theorem r15APWH_ctl_learning :
    r15APWHLearnC ∉ r15APWHLearnRaw.Rs.getD r15APWHLearnRaw.v [] ∧
    r15APPVFinal r15APWHLearnRaw r15APWHLearnRaw.v = [r15APWHLearnA, r15APWHLearnC] ∧
    r15APHSHistX r15APWHLearnRaw = .fork (r15APRTList [r15APRTList [Tree.num 1], .leaf]) .leaf ∧
    r15APRHistOkT (Tree.num r15APWHLearnRaw.n) (r15APHSHistX r15APWHLearnRaw) = true ∧
    r15APWHOut r15APWHLearnRaw =
      .stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APWHLearnA, r15APWHLearnC]))) ∧
    ∃ c, Tree.EvalC r15APIVGuardPipe r15APWHLearnRaw.encode
        (.stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APWHLearnA, r15APWHLearnC])))) c ∧
      c ≤ r15APQCRecB (Tree.size r15APWHLearnRaw.encode) +
        r15APCGPipeC r15APWHLearnRaw.n r15APWHLearnRaw.m r15APWHLearnRaw.K
          (Tree.size r15APWHLearnRaw.encode) + 1018 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe r15APWHLearnRaw.encode r' c' →
        r' = .stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APWHLearnA, r15APWHLearnC]))) ∧
          c' = c := by
  have hs : r15APWHOut r15APWHLearnRaw =
      .stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APWHLearnA, r15APWHLearnC]))) := by
    decide
  obtain ⟨c, hG, hb, hu⟩ := r15APWH_ctl_run r15APWHLearnRaw r15APWH_learnWF
  rw [hs] at hG hu
  exact ⟨by decide, by decide, by decide, by decide, hs, c, hG, hb, hu⟩

/-- Cover-refusal input: `n = m = 2`, `v = 0`, `K = 1`; both peers hold only key 0
and exchange it. -/
def r15APWHCoverRaw : r15APIVRaw :=
  ⟨2, 2, 0, 1, [[r15APWHLearnA], [r15APWHLearnA]], [[1], [0]]⟩

theorem r15APWH_coverWF : r15APWHCoverRaw.WF := by
  unfold r15APIVRaw.WF
  decide

/-- **Cover-refusal control**: a nonempty all-`1` history is accepted, the
selected peer's final list fails the cover check (`m = 2`, one record), and the
actual guard output is `leaf`. -/
theorem r15APWH_ctl_coverRefusal :
    r15APHSHistX r15APWHCoverRaw =
      .fork (r15APRTList [r15APRTList [Tree.num 1], r15APRTList [Tree.num 1]]) .leaf ∧
    r15APRHistOkT (Tree.num r15APWHCoverRaw.n) (r15APHSHistX r15APWHCoverRaw) = true ∧
    r15APRCoverT (Tree.num r15APWHCoverRaw.n) .leaf (Tree.num r15APWHCoverRaw.m)
      (r15APRList (r15APPVFinal r15APWHCoverRaw r15APWHCoverRaw.v)) = false ∧
    r15APWHOut r15APWHCoverRaw = .leaf ∧
    ∃ c, Tree.EvalC r15APIVGuardPipe r15APWHCoverRaw.encode .leaf c ∧
      c ≤ r15APQCRecB (Tree.size r15APWHCoverRaw.encode) +
        r15APCGPipeC r15APWHCoverRaw.n r15APWHCoverRaw.m r15APWHCoverRaw.K
          (Tree.size r15APWHCoverRaw.encode) + 1018 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe r15APWHCoverRaw.encode r' c' →
        r' = .leaf ∧ c' = c := by
  have hs : r15APWHOut r15APWHCoverRaw = .leaf := by decide
  obtain ⟨c, hG, hb, hu⟩ := r15APWH_ctl_run r15APWHCoverRaw r15APWH_coverWF
  rw [hs] at hG hu
  exact ⟨by decide, by decide, by decide, hs, c, hG, hb, hu⟩

end Gat
end TreeCalculus
