/-
UNCOMPILED N2 push-wave draft (network S2 / Exact E2). No local Lean/lake was
run; no remote check. Imports ONLY the reviewed, targeted-compiled
`GatAffinePushRecordSolveExact` (and through it the compiled network,
selector, pipeline and solve/check wrappers); changes no prior byte, no
program, no FO body. One new layer.

# A failing receive propagates to refusal through the executed programs

All runs below are runs of the SAME compiled first-order programs
(`r15APRVQ`: receiver F10, history fold F12, delivery F14, round F15,
all-round F16, schedule F17, selector F24, pipeline F26) and of the SAME
compiled trees `r15APRScheduler`, `r15APRPipeline`, `r15APRSolveCheckPipe`.
No output, status or history is assumed.

Generic chain (`r15APS2Pipe_refuse_run`, `r15APS2Pipeline_refuse`):
* an actual first-round `allRound` run returning `fork sts lgs` whose status
  table fails the compiled round check (`r15APRRoundOkT nT lgs = false`, e.g. by
  `r15APS2StatusOk_bad`: any recorded status `⌜k⌝`, `k ≠ 1`: `0` unaddressed,
  `2` rejected payload, `3` conflict);
* ANY actual run of the remaining rounds from the states it returned;
* then the compiled schedule returns `fork fin (fork lgs hist)`: the failing
  round's status table stays VERBATIM at the head of the returned history,
  whatever the later rounds do (persistence), the compiled history check is
  `false` on it (`r15APS2HistOk_head`), the executed selector returns `leaf` on
  that returned data (`r15APS2Select_badHist`, any snapshot), and one pipeline
  run returns `leaf`, with weight `≤ N_round + N_rest + HistB + 15000`; every
  EvalC run of `r15APRPipeline` and of the solve/check wrapper
  `r15APRSolveCheckPipe` on that input returns `leaf` (EvalC determinism); the
  wrapper's count is the pipeline's plus `3` (its dispatcher's one step and the
  composition's two).

Inhabited failure run (`r15APS2Fail_*`): two peers, one key; peer 0 holds
`⟨0, 0, 1, false⟩`, peer 1 holds `⟨0, 0, 1, true⟩` (same key, different
content), inboxes `0 ← 1`, `1 ← 0`, two rounds, selection for peer 0 with
`n = 2, m = 1`. Each actual receive is an executed conflicting merge
(`r15APRMerge_conflict`), so the receiver returns status `⌜3⌝` with the OLD
state; the scheduler returns the unchanged snapshot and the history
`[[3],[3]]` for both rounds; the pipeline, and the solve/check wrapper,
return `leaf`. Success control (`r15APS2Ok_*`): the same programs and shape
with consistent records (`⟨0, 0, 1, false⟩` at both peers) give statuses `⌜1⌝`
throughout and the pipeline returns the validated instance
`stem (fork ⌜2⌝ (strip R₀))`.

Scope. The failure input is NOT the canonical `r15APRPipeInput G b v` (whose
receives are all merges, `r15APRRecvLog_held`); it is an inconsistent
host-supplied snapshot. Histories here are the program's returned status
values, not an event trace, log of physical messages or allocation record.
Nothing here rolls back state or stops early: the schedule runs all its rounds
(statuses `2`/`3` keep the old state by the receiver's definition) and refusal
happens in the selector. Out-of-range inbox entries remain silently skipped by
the delivery program (network S3); numerals and round count are
unauthenticated host inputs (S7); no funding, host-producer charge or physical
cost. Counts are EvalC compiler-rule counts.
-/
import TreeCalculus.GatAffinePushRecordSolveExact

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Compiled checks on actual statuses -/

/-- Any recorded status other than `⌜1⌝` fails the compiled status check. -/
theorem r15APS2StatusOk_bad (k : Nat) (hk : k ≠ 1) (rest : Tree) :
    r15APRStatusOkT (.fork (Tree.num k) rest) = false := by
  match k, hk with
  | 0, _ => rfl
  | 1, h => exact absurd rfl h
  | _ + 2, _ => rfl

theorem r15APS2RoundOk_head (n' pl rest : Tree) (h : r15APRStatusOkT pl = false) :
    r15APRRoundOkT (.stem n') (.fork pl rest) = false := by
  simp [r15APRRoundOkT, h]

theorem r15APS2RoundOk_tail (n' pl rest : Tree) (h : r15APRRoundOkT n' rest = false) :
    r15APRRoundOkT (.stem n') (.fork pl rest) = false := by
  simp [r15APRRoundOkT, h]

/-- A failing round at the head of a history fails the whole history check. -/
theorem r15APS2HistOk_head (nT lgs hist : Tree) (h : r15APRRoundOkT nT lgs = false) :
    r15APRHistOkT nT (.fork lgs hist) = false := by
  simp [r15APRHistOkT, h]

/-! ## The executed selector refuses a failed history, whatever the snapshot -/

theorem r15APS2Select_badHist (Q : List Tree.FO) (V : r15APRVHyp Q) (nT mT vT snap hist : Tree)
    (hh : r15APRHistOkT nT hist = false) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT (.fork mT vT)) (.fork snap hist)]
      r15APRSelectF .leaf k N ∧ N ≤ r15APRHistB nT hist + 10000 := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRHistOk_run Q V nT hist
  rw [hh] at h1
  exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCL h1 V.histOk (.fork (.var rfl) (.var rfl)) .leaf))))) (by omega)

/-! ## Generic propagation: failing round → persistent status → refusal -/

/-- **A failing first round is retained and refused.** From an actual
`allRound` run whose status table fails the round check, and an actual run of
the remaining rounds, the compiled schedule returns the failing table at the
head of its history, the history check fails on that returned history, and one
pipeline run returns `leaf`. -/
theorem r15APS2Pipe_refuse_run (Q : List Tree.FO) (V : r15APRVHyp Q)
    {nT mT vT states inboxes sts lgs fin hist kT : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states .leaf) inboxes] r15APRAllRoundF
      (.fork sts lgs) k1 N1)
    (hbad : r15APRRoundOkT nT lgs = false)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork kT (.fork sts inboxes)] r15APRScheduleF
      (.fork fin hist) k2 N2) :
    (∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.stem kT) (.fork states inboxes)]
      r15APRScheduleF (.fork fin (.fork lgs hist)) k N ∧ N ≤ N1 + N2 + 4000) ∧
    r15APRHistOkT nT (.fork lgs hist) = false ∧
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))]
      r15APRPipeF .leaf k N ∧ N ≤ N1 + N2 + r15APRHistB nT (.fork lgs hist) + 15000 := by
  obtain ⟨ks, Ns, hs, hNs⟩ := r15APRSched_succ Q V.base h1 h2
  have hh := r15APS2HistOk_head nT lgs hist hbad
  obtain ⟨kc, Nc, hc, hNc⟩ := r15APS2Select_badHist Q V nT mT vT fin (.fork lgs hist) hh
  obtain ⟨k, N, h, hN⟩ := r15APRPipe_comp Q V hs hc
  exact ⟨⟨ks, Ns, hs, hNs⟩, hh, k, N, h, by omega⟩

/-- **The compiled pipeline tree and the solve/check wrapper refuse**, and
every EvalC run of either on that input returns `leaf`. -/
theorem r15APS2Pipeline_refuse {nT mT vT states inboxes sts lgs fin hist kT : Tree}
    {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ r15APRVQ) [.fork (.fork states .leaf) inboxes] r15APRAllRoundF
      (.fork sts lgs) k1 N1)
    (hbad : r15APRRoundOkT nT lgs = false)
    (h2 : Tree.gcRunC (garProg ++ r15APRVQ) [.fork kT (.fork sts inboxes)] r15APRScheduleF
      (.fork fin hist) k2 N2) :
    ∃ N, Tree.EvalC r15APRPipeline
        (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) .leaf (N + 18) ∧
      N ≤ N1 + N2 + r15APRHistB nT (.fork lgs hist) + 15000 ∧
      Tree.EvalC r15APRSolveCheckPipe
        (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) .leaf
        ((N + 18) + 1 + 2) ∧
      (∀ {r : Tree} {c : Nat}, Tree.EvalC r15APRPipeline
        (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) r c →
        r = .leaf ∧ c = N + 18) ∧
      (∀ {r : Tree} {c : Nat}, Tree.EvalC r15APRSolveCheckPipe
        (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) r c →
        r = .leaf ∧ c = (N + 18) + 1 + 2) := by
  obtain ⟨_, _, k, N, h, hN⟩ := r15APS2Pipe_refuse_run r15APRVQ r15APRVQ_hyp' (mT := mT) (vT := vT)
    h1 hbad h2
  have hP : Tree.EvalC r15APRPipeline
      (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) .leaf (N + 18) :=
    gcEntry_sim r15APRVQ_hyp'.pipe h
  have hW : Tree.EvalC r15APRSolveCheckPipe
      (.fork (.fork nT (.fork mT vT)) (.fork (.stem kT) (.fork states inboxes))) .leaf
      ((N + 18) + 1 + 2) := r15NetCompose_cost (u := N + 18) (v := 1) hP r15APRWc_leaf
  exact ⟨N, hP, hN, hW, fun h' => h'.det hP, fun h' => h'.det hW⟩

/-! ## One executed round for one peer with one sender -/

/-- Peer `v` receives the actual sender output of peer `w`: one executed
delivery, one executed receive (status and state as computed by the receiver
from the actual merge), and the history fold. -/
theorem r15APS2Round (Q : List Tree.FO) (HL : r15APRLHyp Q) (Rs : Nat → List r15APRRec)
    (n v w : Nat) (hv : v < n) (hw : w < n) (hL : r15APRSorted 0 (Rs w) = true)
    (status st' : Tree)
    (hout : r15APRRecvOut v (Rs v) (r15APRMerge (Rs v) (Rs w)) = .fork status st') :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (Rs u)) 0 n)) (Tree.num v))
        (r15APRTList [Tree.num w])]
      r15APRRoundF (.fork st' (.fork status .leaf)) k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APRNth_run Q HL v (r15APRStates (fun u => r15APRState u (Rs u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, _⟩ := r15APRDeliver_run Q HL Rs n v [w]
    (fun x hx => by rw [List.mem_singleton] at hx; omega)
  have h2' : Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (Rs u)) 0 n)) (Tree.num v))
        (r15APRTList [Tree.num w])] r15APRDeliverF (.fork (r15APRMsg w v (Rs w)) .leaf) k2 N2 :=
    h2
  obtain ⟨k3, N3, h3, _⟩ := r15APRRecv_accepted Q HL.base v (Rs v) (Tree.num w) (Rs w) hL
  rw [hout] at h3
  have h3' : Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v (Rs v)) (r15APRMsg w v (Rs w))]
      r15APRRecvF (.fork status st') k3 N3 := h3
  obtain ⟨k4, N4, h4, _⟩ := r15APRRecvLog_nil Q st'
  obtain ⟨k5, N5, h5, _⟩ := r15APRRecvLog_cons Q HL h3' h4
  obtain ⟨k6, N6, h6, _⟩ := r15APRRound_comp Q HL h1 h2' h5
  exact ⟨k6, N6, h6⟩

/-! ## The two-peer instance shape -/

def r15APS2RecA : r15APRRec := ⟨0, 0, 1, false⟩
def r15APS2RecB : r15APRRec := ⟨0, 0, 1, true⟩

def r15APS2Rs (A B : List r15APRRec) : Nat → List r15APRRec
  | 0 => A
  | _ => B

def r15APS2States (A B : List r15APRRec) : Tree :=
  r15APRTList (r15APRStates (fun u => r15APRState u (r15APS2Rs A B u)) 0 2)

def r15APS2Inboxes : Tree := r15APRTList [r15APRTList [Tree.num 1], r15APRTList [Tree.num 0]]

/-- The status table of one round in which both peers record status `⌜s⌝`. -/
def r15APS2Log (s : Nat) : Tree := r15APRTList [r15APRTList [Tree.num s], r15APRTList [Tree.num s]]

def r15APS2SchedIn (A B : List r15APRRec) : Tree :=
  .fork (Tree.num 2) (.fork (r15APS2States A B) r15APS2Inboxes)

/-- Pipeline input: `n = 2`, `m = 1`, selection for peer `0`, two rounds. -/
def r15APS2Input (A B : List r15APRRec) : Tree :=
  .fork (.fork (Tree.num 2) (.fork (Tree.num 1) (Tree.num 0))) (r15APS2SchedIn A B)

theorem r15APS2AllRound (Q : List Tree.FO) (HS : r15APRSHyp Q) (S : Tree)
    {st0 st1 lg0 lg1 : Tree} {k0 N0 k1 N1 : Nat}
    (h0 : Tree.gcRunC (garProg ++ Q) [.fork (.fork S (Tree.num 0)) (r15APRTList [Tree.num 1])]
      r15APRRoundF (.fork st0 lg0) k0 N0)
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork (.fork S (Tree.num 1)) (r15APRTList [Tree.num 0])]
      r15APRRoundF (.fork st1 lg1) k1 N1) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork S .leaf) r15APS2Inboxes] r15APRAllRoundF
      (.fork (r15APRTList [st0, st1]) (r15APRTList [lg0, lg1])) k N := by
  obtain ⟨ka, Na, ha, _⟩ := r15APRAllRound_nil Q (.fork S (.stem (.stem .leaf)))
  obtain ⟨kb, Nb, hb, _⟩ := r15APRAllRound_cons Q HS h1 ha
  obtain ⟨kc, Nc, hc, _⟩ := r15APRAllRound_cons Q HS h0 hb
  exact ⟨kc, Nc, hc⟩

theorem r15APS2Sched1 (Q : List Tree.FO) (HS : r15APRSHyp Q) {S lgs : Tree} {k N : Nat}
    (h : Tree.gcRunC (garProg ++ Q) [.fork (.fork S .leaf) r15APS2Inboxes] r15APRAllRoundF
      (.fork S lgs) k N) :
    ∃ k' N', Tree.gcRunC (garProg ++ Q) [.fork (Tree.num 1) (.fork S r15APS2Inboxes)]
      r15APRScheduleF (.fork S (.fork lgs .leaf)) k' N' := by
  obtain ⟨k0, N0, h0, _⟩ := r15APRSched_zero Q S r15APS2Inboxes
  obtain ⟨k1, N1, h1, _⟩ := r15APRSched_succ Q HS h h0
  exact ⟨k1, N1, h1⟩

theorem r15APS2Sched2 (Q : List Tree.FO) (HS : r15APRSHyp Q) {S lgs : Tree} {k N : Nat}
    (h : Tree.gcRunC (garProg ++ Q) [.fork (.fork S .leaf) r15APS2Inboxes] r15APRAllRoundF
      (.fork S lgs) k N) :
    ∃ k' N', Tree.gcRunC (garProg ++ Q) [.fork (Tree.num 2) (.fork S r15APS2Inboxes)]
      r15APRScheduleF (.fork S (.fork lgs (.fork lgs .leaf))) k' N' := by
  obtain ⟨k1, N1, h1⟩ := r15APS2Sched1 Q HS h
  obtain ⟨k2, N2, h2, _⟩ := r15APRSched_succ Q HS h h1
  exact ⟨k2, N2, h2⟩

/-! ## The inhabited failure run -/

theorem r15APS2Merge_AB : r15APRMerge [r15APS2RecA] [r15APS2RecB] = none :=
  r15APRMerge_conflict r15APS2RecA r15APS2RecB [] [] rfl (by decide)

theorem r15APS2Merge_BA : r15APRMerge [r15APS2RecB] [r15APS2RecA] = none :=
  r15APRMerge_conflict r15APS2RecB r15APS2RecA [] [] rfl (by decide)

/-- **The actual round with conflicting records**: both receives are executed
conflicting merges, each peer records status `⌜3⌝` and keeps its OLD state. -/
theorem r15APS2Fail_allRound (Q : List Tree.FO) (HS : r15APRSHyp Q) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APS2States [r15APS2RecA] [r15APS2RecB]) .leaf) r15APS2Inboxes]
      r15APRAllRoundF
      (.fork (r15APS2States [r15APS2RecA] [r15APS2RecB]) (r15APS2Log 3)) k N := by
  have HL := HS.base
  obtain ⟨k0, N0, h0⟩ := r15APS2Round Q HL (r15APS2Rs [r15APS2RecA] [r15APS2RecB]) 2 0 1
    (by decide) (by decide) (by decide) (Tree.num 3) (r15APRState 0 [r15APS2RecA])
    ((congrArg (r15APRRecvOut 0 [r15APS2RecA]) r15APS2Merge_AB).trans rfl)
  obtain ⟨k1, N1, h1⟩ := r15APS2Round Q HL (r15APS2Rs [r15APS2RecA] [r15APS2RecB]) 2 1 0
    (by decide) (by decide) (by decide) (Tree.num 3) (r15APRState 1 [r15APS2RecB])
    ((congrArg (r15APRRecvOut 1 [r15APS2RecB]) r15APS2Merge_BA).trans rfl)
  obtain ⟨k, N, h⟩ := r15APS2AllRound Q HS (r15APS2States [r15APS2RecA] [r15APS2RecB]) h0 h1
  exact ⟨k, N, h⟩

/-- The failing round's status table fails the compiled round check
(derived from the recorded status `⌜3⌝`, not assumed). -/
theorem r15APS2Fail_roundOk : r15APRRoundOkT (Tree.num 2) (r15APS2Log 3) = false :=
  r15APS2RoundOk_head (Tree.num 1) (r15APRTList [Tree.num 3])
    (r15APRTList [r15APRTList [Tree.num 3]]) (r15APS2StatusOk_bad 3 (by decide) .leaf)

/-- **The compiled scheduler on the failing input**: it runs both rounds and
returns the unchanged snapshot and the history `[[3],[3]]` twice. -/
theorem r15APS2Fail_scheduler :
    ∃ N, Tree.EvalC r15APRScheduler (r15APS2SchedIn [r15APS2RecA] [r15APS2RecB])
      (.fork (r15APS2States [r15APS2RecA] [r15APS2RecB])
        (.fork (r15APS2Log 3) (.fork (r15APS2Log 3) .leaf))) (N + 18) := by
  obtain ⟨k, N, h⟩ := r15APS2Fail_allRound r15APRSQ r15APRSQ_hyp'
  obtain ⟨k', N', h'⟩ := r15APS2Sched2 r15APRSQ r15APRSQ_hyp' h
  exact ⟨N', gcEntry_sim r15APRSQ_hyp'.sched h'⟩

/-- **The compiled pipeline and the solve/check wrapper refuse the SAME
returned data**, on every run. -/
theorem r15APS2Fail_refuse :
    ∃ N, Tree.EvalC r15APRPipeline (r15APS2Input [r15APS2RecA] [r15APS2RecB]) .leaf (N + 18) ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APS2Input [r15APS2RecA] [r15APS2RecB]) .leaf
        ((N + 18) + 1 + 2) ∧
      (∀ {r : Tree} {c : Nat},
        Tree.EvalC r15APRPipeline (r15APS2Input [r15APS2RecA] [r15APS2RecB]) r c →
        r = .leaf ∧ c = N + 18) ∧
      (∀ {r : Tree} {c : Nat},
        Tree.EvalC r15APRSolveCheckPipe (r15APS2Input [r15APS2RecA] [r15APS2RecB]) r c →
        r = .leaf ∧ c = (N + 18) + 1 + 2) := by
  obtain ⟨k, N, h⟩ := r15APS2Fail_allRound r15APRVQ r15APRVQ_hyp'.base
  obtain ⟨k', N', h'⟩ := r15APS2Sched1 r15APRVQ r15APRVQ_hyp'.base h
  obtain ⟨M, hP, _, hW, hu1, hu2⟩ := r15APS2Pipeline_refuse (mT := Tree.num 1) (vT := Tree.num 0)
    h r15APS2Fail_roundOk h'
  exact ⟨M, hP, hW, hu1, hu2⟩

/-! ## Success control: same programs and shape, consistent records -/

theorem r15APS2Merge_AA : r15APRMerge [r15APS2RecA] [r15APS2RecA] = some [r15APS2RecA] :=
  (r15APRMerge_same r15APS2RecA [] []).trans rfl

theorem r15APS2Ok_allRound (Q : List Tree.FO) (HS : r15APRSHyp Q) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APS2States [r15APS2RecA] [r15APS2RecA]) .leaf) r15APS2Inboxes]
      r15APRAllRoundF
      (.fork (r15APS2States [r15APS2RecA] [r15APS2RecA]) (r15APS2Log 1)) k N := by
  have HL := HS.base
  obtain ⟨k0, N0, h0⟩ := r15APS2Round Q HL (r15APS2Rs [r15APS2RecA] [r15APS2RecA]) 2 0 1
    (by decide) (by decide) (by decide) (Tree.num 1) (r15APRState 0 [r15APS2RecA])
    ((congrArg (r15APRRecvOut 0 [r15APS2RecA]) r15APS2Merge_AA).trans rfl)
  obtain ⟨k1, N1, h1⟩ := r15APS2Round Q HL (r15APS2Rs [r15APS2RecA] [r15APS2RecA]) 2 1 0
    (by decide) (by decide) (by decide) (Tree.num 1) (r15APRState 1 [r15APS2RecA])
    ((congrArg (r15APRRecvOut 1 [r15APS2RecA]) r15APS2Merge_AA).trans rfl)
  obtain ⟨k, N, h⟩ := r15APS2AllRound Q HS (r15APS2States [r15APS2RecA] [r15APS2RecA]) h0 h1
  exact ⟨k, N, h⟩

theorem r15APS2Ok_select :
    r15APRSelectSpec 2 1 0 [r15APRState 0 [r15APS2RecA], r15APRState 1 [r15APS2RecA]]
        (.fork (r15APS2Log 1) (.fork (r15APS2Log 1) .leaf)) =
      .stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APS2RecA]))) := by
  decide

/-- **Success control**: the compiled pipeline returns the validated instance. -/
theorem r15APS2Ok_pipeline :
    ∃ N, Tree.EvalC r15APRPipeline (r15APS2Input [r15APS2RecA] [r15APS2RecA])
      (.stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APS2RecA])))) (N + 18) := by
  have V := r15APRVQ_hyp'
  obtain ⟨k, N, h⟩ := r15APS2Ok_allRound r15APRVQ V.base
  obtain ⟨k', N', h'⟩ := r15APS2Sched2 r15APRVQ V.base h
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APRVQ V 2 1 0
    [r15APRState 0 [r15APS2RecA], r15APRState 1 [r15APS2RecA]]
    (.fork (r15APS2Log 1) (.fork (r15APS2Log 1) .leaf))
  rw [r15APS2Ok_select] at h2
  have h2' : Tree.gcRunC (garProg ++ r15APRVQ)
      [.fork (.fork (Tree.num 2) (.fork (Tree.num 1) (Tree.num 0)))
        (.fork (r15APS2States [r15APS2RecA] [r15APS2RecA])
          (.fork (r15APS2Log 1) (.fork (r15APS2Log 1) .leaf)))]
      r15APRSelectF (.stem (.fork (Tree.num 2) (r15APRStripT (r15APRList [r15APS2RecA])))) k2 N2 :=
    h2
  obtain ⟨k3, N3, h3, _⟩ := r15APRPipe_comp r15APRVQ V h' h2'
  exact ⟨N3, gcEntry_sim V.pipe h3⟩

end Gat
end TreeCalculus
