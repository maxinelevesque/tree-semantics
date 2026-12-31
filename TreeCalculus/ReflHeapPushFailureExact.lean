/-
# Exact raw success/failure correspondence and unique spent resources

Determinism is used on elementary transitions. Two terminal executions from
one start have the SAME endpoint, transition count and allocation count.
Consequently the explicit machine rejects iff the actual source returns
None. A done endpoint exposes the exact represented successful source state;
the omitted ghost trace is not reconstructed from a runtime projection.

Not proved here: a polynomial bound for arbitrary failed code, external
layout or physical host runtime.
-/
import TreeCalculus.ReflHeapPushFailedEval

namespace TreeCalculus
namespace Tree

/-- Resource equality follows from deterministic steps and actual terminal
paths, rather than from separately identified existential resource totals. -/
theorem rhpRExec_halt_unique {c d e : rhpRCfg} {s t a b : Nat}
    (h : rhpRExec c s a d) (g : rhpRExec c t b e)
    (hd : rhpRNext d = none) (he : rhpRNext e = none) :
    d = e ∧ s = t ∧ a = b := by
  have main : ∀ {c d : rhpRCfg} {s a : Nat}, rhpRExec c s a d →
      ∀ {e : rhpRCfg} {t b : Nat}, rhpRExec c t b e →
        rhpRNext d = none → rhpRNext e = none → d = e ∧ s = t ∧ a = b := by
    intro c d s a h
    induction h with
    | refl c =>
      intro e t b g hd he
      cases g with
      | refl => exact ⟨rfl, rfl, rfl⟩
      | cons hs ht =>
        have hn := rhpRStep_next hs
        rw [hd] at hn
        cases hn
    | cons hs ht ih =>
      intro e t b g hd he
      cases g with
      | refl =>
        have hn := rhpRStep_next hs
        rw [he] at hn
        cases hn
      | cons hs' ht' =>
        obtain ⟨rfl, rfl⟩ := rhpRStep_deterministic hs hs'
        obtain ⟨hend, hsteps, halloc⟩ := ih ht' hd he
        exact ⟨hend, by omega, by omega⟩
  exact main h g hd he

theorem rhpRNext_failed (D : rhpRuntime) (k : rhpRStack) :
    rhpRNext ⟨D, .failed, k⟩ = none := rfl

theorem rhpRNext_done (D : rhpRuntime) (r : rhpUnary) :
    rhpRNext ⟨D, .done r, []⟩ = none := rfl

/-- Exact raw rejection, including arbitrary malformed heaps/memos and
exhaustion inside any recursive child. The failed stack may be nonempty. -/
theorem rhpFull_none_iff (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat) :
    r15HeapEval fuel p a b S = none ↔
      rhpRRejects ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ := by
  constructor
  · intro h
    exact rhpFull_none_simulates fuel p S a b h []
  · rintro ⟨D, k, steps, allocated, hpath⟩
    cases he : r15HeapEval fuel p a b S with
    | none => rfl
    | some pair =>
      rcases pair with ⟨r, T⟩
      obtain ⟨ts, allocS, hs, _⟩ := rhpFull_success_done he
      obtain ⟨hc, _, _⟩ := rhpRExec_halt_unique hpath hs (rhpRNext_failed D k)
        (rhpRNext_done (rhpRuntimeOf T) (rhpUnaryOf r))
      have hz := congrArg rhpRCfg.code hc
      cases hz

/-- A runtime done state determines an actual source success with exactly
that root and heap/memo/counter representation. It does not identify erased
ghost histories or claim that an arbitrary raw success is semantically valid. -/
theorem rhpFull_done_iff (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (D : rhpRuntime) (root : rhpUnary) :
    rhpRPath ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ ⟨D, .done root, []⟩ ↔
      ∃ r T, r15HeapEval fuel p a b S = some (r, T) ∧
        D = rhpRuntimeOf T ∧ root = rhpUnaryOf r := by
  constructor
  · rintro ⟨steps, allocated, hp⟩
    cases he : r15HeapEval fuel p a b S with
    | none =>
      obtain ⟨E, k, tf, af, hf⟩ := rhpFull_none_simulates fuel p S a b he []
      obtain ⟨hc, _, _⟩ := rhpRExec_halt_unique hp hf (rhpRNext_done D root)
        (rhpRNext_failed E k)
      have hz := congrArg rhpRCfg.code hc
      cases hz
    | some pair =>
      rcases pair with ⟨r, T⟩
      obtain ⟨ts, alloc, hs, _⟩ := rhpFull_success_done he
      obtain ⟨hc, _, _⟩ := rhpRExec_halt_unique hp hs (rhpRNext_done D root)
        (rhpRNext_done (rhpRuntimeOf T) (rhpUnaryOf r))
      have hD : D = rhpRuntimeOf T := congrArg rhpRCfg.data hc
      have hroot : root = rhpUnaryOf r := by
        exact rhpRCode.done.inj (congrArg rhpRCfg.code hc)
      exact ⟨r, T, rfl, hD, hroot⟩
  · rintro ⟨r, T, he, rfl, rfl⟩
    obtain ⟨steps, allocated, hp, _⟩ := rhpFull_success_done he
    exact ⟨steps, allocated, hp⟩

end Tree
end TreeCalculus
