/-
# A real rejection between two successful installations, in one agent run

Source draft (Item06 lane 3 continuation, 16 November 2026). NOT YET COMPILED.
Imports the compiled `IntRecNextRuntime` and the
UNCOMPILED `IntRecNextAgent`; this file and Agent are the two unchecked layers.

One run of the fixed agent `irnAgent irpProductReceiver irpProductQuery` on the
stream `install rcv1; query; bad; query; install rcv2; query; end`:

* the first install returns `s1`, the state actually produced by the accepted
  receiver;
* `bad` is rejected by the ACTUAL receiver run on `fork s1 bad`
  (`irnRecv_counted`, `irnRecv_reject`), which returns `s1` byte-for-byte at an
  exact count `R + 18`; the following query reads that retained `s1`;
* the second install runs on `s1`, not on the original state.

`irnStream_rejectBetween` is generic: the two query runs are EXPLICIT
hypotheses on the two returned states `s1`, `s2` only. No query totality on
arbitrary states is claimed. `irnStream_bench` discharges every hypothesis
for the accepted product source under `[2]`, the same source with a corrupted
environment, then `[8]`.

Not proved here. Count trees (`k`) do not occur in this stream; the loop's
malformed-`k` behavior (one query per leading stem, then `stem leaf`) is
unchanged. No preinstalled-baseline comparison is made in this file; the
original-package baseline of `IntRecNextRuntime` is separate. Rule counts only.
-/
import TreeCalculus.IntRecNextRuntime
import TreeCalculus.IntRecNextAgent

namespace TreeCalculus
open Tree Expr

/-- **Rejection between installations, generic.** The rejected message costs
the actual receiver run on the retained state; the queries are assumed to
return only on the two states the receiver actually produced. -/
theorem irnStream_rejectBetween {s0 rcv1 bad rcv2 s1 s2 r1 r2 : Tree} {P1 P2 E1 E2 : Nat}
    (h1 : EvalC irpProductReceiver (.fork s0 rcv1) s1 P1)
    (hrej : ∀ ast exe, irnAdmitRaw bad ≠ .fork ast exe)
    (h2 : EvalC irpProductReceiver (.fork s1 rcv2) s2 P2)
    (hq1 : EvalC irpProductQuery s1 r1 E1) (hq2 : EvalC irpProductQuery s2 r2 E2) :
    ∃ R,
      EvalC irpProductReceiver (.fork s1 bad) s1 (R + 18) ∧
      EvalC (irnAgent irpProductReceiver irpProductQuery)
        (.fork (.fork rcv1 (.stem (.fork bad (.stem (.fork rcv2 (.stem .leaf)))))) s0)
        (.fork r1 (.fork r1 (.fork r2 s2)))
        (P1 + R + P2 + 2 * E1 + E2 + 2437) := by
  obtain ⟨R, hR⟩ := irnRecv_counted s1 bad
  rw [irnRecv_reject s1 bad hrej] at hR
  refine ⟨R, hR, irnAgentC ?_⟩
  refine (irnAgentRun.update h1 (irnAgentRun.query hq1 (irnAgentRun.update hR
    (irnAgentRun.query hq1 (irnAgentRun.update h2 (irnAgentRun.query hq2
      (irnAgentRun.done s2))))))).cast ?_
  omega

/-- **The accepted benchmark instance.** Install under `[2]` (head 5), reject
the same source with a corrupted environment while keeping the `[2]` package,
query it again (head 5), install under `[8]` over that retained package
(head 11), and return the `[8]` package. -/
theorem irnStream_bench (p old : Tree) (n : Nat) :
    ∃ P₂ R P₈ E₂ E₈,
      EvalC irpProductReceiver
        (.fork (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n)))
          (irnBenchBadReceived n))
        (.fork p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))) (R + 18) ∧
      EvalC (irnAgent irpProductReceiver irpProductQuery)
        (.fork (.fork (irnMsg [2] n) (.stem (.fork (irnBenchBadReceived n)
          (.stem (.fork (irnMsg [8] n) (.stem .leaf)))))) (.fork p old))
        (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
          (.fork (.fork (num 5) (num (irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n))))
            (.fork (.fork (num 11)
                (num (irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n))))
              (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n))))))
        (P₂ + R + P₈ + 2 * E₂ + E₈ + 2437) := by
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
  exact ⟨P₂, R, P₈, E₂, E₈, hR, hrun⟩

end TreeCalculus
