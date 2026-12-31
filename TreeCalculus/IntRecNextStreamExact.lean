/-
# Exported component counts for the two canonical stream benchmarks

Source draft (Item06 lane 3, response to Agent/Stream review R1 S1, 16
November 2026). Not compiled when written. Imports only the targeted-compiled
`IntRecNextStream` (with Agent, Runtime, Loop beneath it), so this file is the
single unchecked layer. It changes no earlier statement or byte.

S1: `irnAgent_twoInstalls` and `irnStream_bench` export the agent output but
leave each `P`/`E` hidden inside the total. Here the same runs are exported
together. Each statement gives:

* every receiver run on the state it actually starts from (successful
  installs and the rejection);
* every query run on the state it actually reads;
* the one agent execution whose total is exactly their sum plus the stream
  constants;
* uniqueness of that output and count (`EvalC.det`).

The proofs go through the existing `irnAgentC` / `irnStream_rejectBetween`
and the accepted receiver/query lemmas only.

Two distinctions, stated as lemmas rather than prose:
* `irnMsg_sameSource`: the two installs carry the SAME source tree and
  DIFFERENT environment bytes. The change is a change of closed environment,
  not of source.
* `irnRecv_success_guardOnly`: a successful receiver result depends on the old
  state only through its guard. Running the second install on the retained
  state is therefore STRUCTURAL threading, not an observable dependence on the
  old package. Observable retention is witnessed only by the query after the
  rejection (head 5 again).

Not proved here: no new stateful update, no status/terminator in the output,
no raw-stream totality, no stream baseline comparison, no physical resources.
-/
import TreeCalculus.IntRecNextStream

namespace TreeCalculus
open Tree Expr

/-- Same source component, different environment bytes. -/
theorem irnMsg_sameSource (n : Nat) :
    (∃ src, irnMsg [2] n = .fork (irpEnvBytes [2]) src ∧ irnMsg [8] n = .fork (irpEnvBytes [8]) src) ∧
    irpEnvBytes [2] ≠ irpEnvBytes [8] :=
  ⟨⟨_, rfl, rfl⟩, by decide⟩

/-- A successful receiver result reads only the guard of the old state. -/
theorem irnRecv_success_guardOnly {rcv ast exe : Tree} (h : irnAdmitRaw rcv = .fork ast exe)
    (p a b : Tree) :
    irnRecvResult (.fork p a) rcv = .fork p (.fork ast exe) ∧
    irnRecvResult (.fork p b) rcv = irnRecvResult (.fork p a) rcv := by
  constructor <;> simp only [irnRecvResult, h, irnGuard]

/-- **Two installations, components exported.** -/
theorem irnAgent_twoInstalls_exact (p old : Tree) (n : Nat) :
    ∃ P₂ E₂ P₈ E₈,
      EvalC irpProductReceiver (.fork (.fork p old) (irnMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) P₂ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
        (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n)))) E₂ ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnMsg [8] n))
        (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) P₈ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))
        (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n)))) E₈ ∧
      EvalC (irnAgent irpProductReceiver irpProductQuery)
        (.fork (.fork (irnMsg [2] n) (.stem (.stem (.fork (irnMsg [8] n) (.stem (.stem .leaf))))))
          (.fork p old))
        (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
          (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
            (.fork (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
              (.fork (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
                (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))))))
        (P₂ + P₈ + 2 * E₂ + 2 * E₈ + 2195) ∧
      ∀ out m, EvalC (irnAgent irpProductReceiver irpProductQuery)
          (.fork (.fork (irnMsg [2] n) (.stem (.stem (.fork (irnMsg [8] n) (.stem (.stem .leaf))))))
            (.fork p old)) out m →
        out = (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
          (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
            (.fork (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
              (.fork (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
                (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))))) ∧
        m = P₂ + P₈ + 2 * E₂ + 2 * E₈ + 2195 := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  have hv₂ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₈ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  obtain ⟨P₂, hP₂⟩ := hv₂.cost
  obtain ⟨P₈, hP₈⟩ := hv₈.cost
  have hq₂ := (irpProductReturned_query p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂ hv₂).2
  have hq₈ := (irpProductReturned_query p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈ hv₈).2
  rw [irpUsedFamily_values.1] at hq₂
  rw [irpUsedFamily_values.2] at hq₈
  obtain ⟨E₂, hE₂⟩ := hq₂.cost
  obtain ⟨E₈, hE₈⟩ := hq₈.cost
  have hrun := irnAgentC ((irnAgentRun.update hP₂ (irnAgentRun.query hE₂ (irnAgentRun.query hE₂
    (irnAgentRun.update hP₈ (irnAgentRun.query hE₈ (irnAgentRun.query hE₈
      (irnAgentRun.done _))))))).cast (c' := P₂ + P₈ + 2 * E₂ + 2 * E₈ + 2195) (by omega))
  refine ⟨P₂, E₂, P₈, E₈, hP₂, hE₂, hP₈, hE₈, hrun, fun out m h => ?_⟩
  obtain ⟨e1, e2⟩ := hrun.det h
  exact ⟨e1.symm, e2.symm⟩

/-- **Rejection between installations, components exported.** -/
theorem irnStream_bench_exact (p old : Tree) (n : Nat) :
    ∃ P₂ R P₈ E₂ E₈,
      EvalC irpProductReceiver (.fork (.fork p old) (irnMsg [2] n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) P₂ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
        (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n)))) E₂ ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
          (irnBenchBadReceived n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (R + 18) ∧
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (irnMsg [8] n))
        (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))) P₈ ∧
      EvalC irpProductQuery (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))
        (.fork (num 11) (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n)))) E₈ ∧
      EvalC (irnAgent irpProductReceiver irpProductQuery)
        (.fork (.fork (irnMsg [2] n) (.stem (.fork (irnBenchBadReceived n)
          (.stem (.fork (irnMsg [8] n) (.stem .leaf)))))) (.fork p old))
        (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
          (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
            (.fork (.fork (num 11)
                (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
              (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))))
        (P₂ + R + P₈ + 2 * E₂ + E₈ + 2437) ∧
      ∀ out m, EvalC (irnAgent irpProductReceiver irpProductQuery)
          (.fork (.fork (irnMsg [2] n) (.stem (.fork (irnBenchBadReceived n)
            (.stem (.fork (irnMsg [8] n) (.stem .leaf)))))) (.fork p old)) out m →
        out = (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
          (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
            (.fork (.fork (num 11)
                (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
              (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))))) ∧
        m = P₂ + R + P₈ + 2 * E₂ + E₈ + 2437 := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  have hv₂ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₈ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  obtain ⟨P₂, hP₂⟩ := hv₂.cost
  obtain ⟨P₈, hP₈⟩ := hv₈.cost
  have hq₂ := (irpProductReturned_query p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂ hv₂).2
  have hq₈ := (irpProductReturned_query p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈ hv₈).2
  rw [irpUsedFamily_values.1] at hq₂
  rw [irpUsedFamily_values.2] at hq₈
  obtain ⟨E₂, hE₂⟩ := hq₂.cost
  obtain ⟨E₈, hE₈⟩ := hq₈.cost
  obtain ⟨R, hR, hrun⟩ := irnStream_rejectBetween (bad := irnBenchBadReceived n) hP₂
    (fun ast exe h => by rw [irnBench_badEnv_rejected] at h; cases h) hP₈ hE₂ hE₈
  refine ⟨P₂, R, P₈, E₂, E₈, hP₂, hE₂, hR, hP₈, hE₈, hrun, fun out m h => ?_⟩
  obtain ⟨e1, e2⟩ := hrun.det h
  exact ⟨e1.symm, e2.symm⟩

end TreeCalculus
