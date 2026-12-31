/-
UNCOMPILED N2 push-wave draft (SolverTail review T2 / SolverSize review Z1).
No local Lean/lake was run; no remote check. Imports ONLY the reviewed,
targeted-compiled `GatAffinePushRecordSolveExact` and
`GatAffinePushRecordSolverSize`; changes no prior byte. One new layer.

# The communicated solve-and-check pipe with bounded solver and verifier counts

Restates RecordSolveExact's `r15APRSolveCheckPipe_exact`/`_full` (and the
solve-only `r15APRSolvePipe_full`, and the refusal branch) for the SAME program
`r15APRSolveCheckPipe`, the SAME input `r15APRPipeInput G b v`, the SAME
extracted instance `r15APInstance G b` and the SAME witness
`r15APRawCode (r15AffinePushSolveRaw G b)`. The new bounds are obtained by
applying SolverSize's all-run lemmas (`r15APSZSolver_unique`,
`r15APSZVerifier_unique`, both from `Tree.EvalC.det`) to the concrete solver and
verifier runs that RecordSolveExact already exports; no component ceiling is
supplied and no different run is used:
* `Ns ≤ r15APSTSolveB s s` and `Nv ≤ r15APSZVerB s`, with
  `s := r15APSize (r15APInstance G b)`, the serialized node count of the
  EXTRACTED instance (the pipeline's validated output), NOT of the pipeline input;
* the whole composed run has count exactly `N1 + Ns + Nv + 65`, and every run of
  `r15APRSolveCheckPipe` on this input has that count;
* `N1 ≤ r15APRPipeB G b v` stays explicit: `PipeB` is the recursive,
  data-dependent pipeline bound (network S6), NOT closed here.

So the total `≤ r15APRPipeB G b v + r15APSTSolveB s s + r15APSZVerB s + 65` is
NOT a whole-input bound: `PipeB` is not closed and `s` is not yet bounded by
`r15APSize (r15APRPipeInput G b v)`. Unchanged scope: acceptance hypothesis
`hconn` (every edge's source reachable from `v`); refusal branch (some source
unreachable) has no solver/verifier run; original verifier, solver, fuel and
encodings; canonical host-supplied input; EvalC compiler-rule counts, not FO
node counts, copying, space or physical cost; no malformed-input, funding,
authentication or axiom claim.
-/
import TreeCalculus.GatAffinePushRecordSolveExact
import TreeCalculus.GatAffinePushRecordSolverSize

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-- **Messages → validated selection → solver → original verifier**, with the
actual component runs, the solver and verifier counts bounded in the extracted
instance's size `s`, and the composed run at count `N1 + Ns + Nv + 65`. -/
theorem r15APCBSolveCheckPipe_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APSZVerB (r15APSize (r15APInstance G b)) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        (N1 + Ns + Nv + 65) ∧
      N1 + Ns + Nv + 65 ≤ r15APRPipeB G b v +
        r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) +
        r15APSZVerB (r15APSize (r15APInstance G b)) + 65 := by
  obtain ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv0, hcomp⟩ := r15APRSolveCheckPipe_exact G b v hconn
  have hNs := (r15APSZSolver_unique G b hs).2
  have hNv := (r15APSZVerifier_unique G b hv).2
  have he : (N1 + 18) + ((((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) + 1) + 2 =
      N1 + Ns + Nv + 65 := by omega
  rw [he] at hcomp
  exact ⟨N1, Ns, Nv, h1, hN1, hs, by omega, hv, by omega, hNv0, hcomp, by omega⟩

/-- **Every run** of the solve-and-check pipe on this input returns the
instance, witness and acceptance, at count `N1 + Ns + Nv + 65` for the exported
actual component runs, with `Ns`, `Nv` bounded in `s` and `N1 ≤ PipeB`. -/
theorem r15APCBSolveCheckPipe_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APSZVerB (r15APSize (r15APInstance G b)) ∧
      r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
      c = N1 + Ns + Nv + 65 ∧
      c ≤ r15APRPipeB G b v +
        r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) +
        r15APSZVerB (r15APSize (r15APInstance G b)) + 65 := by
  obtain ⟨N1, Ns, Nv, h1, hN1, hs, hv, _, hr, hc⟩ := r15APRSolveCheckPipe_full G b v hconn h
  have hNs := (r15APSZSolver_unique G b hs).2
  have hNv := (r15APSZVerifier_unique G b hv).2
  exact ⟨N1, Ns, Nv, h1, hN1, hs, by omega, hv, by omega, hr, by omega, by omega⟩

/-- Refusal branch, unchanged in scope: every run returns `leaf` at count
`N1 + 21` with `N1 ≤ PipeB`; no solver or verifier runs. -/
theorem r15APCBSolveCheckPipe_refuse_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ r = .leaf ∧ c = N1 + 21 ∧ c ≤ r15APRPipeB G b v + 21 := by
  obtain ⟨N1, h1, hN1, hr, hc⟩ := r15APRSolveCheckPipe_refuse_full G b v e he h
  exact ⟨N1, h1, hN1, hr, by omega, by omega⟩

/-- The solve-only pipe: every run returns the witness at count `N1 + Ns + 39`,
`Ns ≤ r15APSTSolveB s s`, `N1 ≤ PipeB`. -/
theorem r15APCBSolvePipe_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c) :
    ∃ N1 Ns,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) ∧
      r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ c = N1 + Ns + 39 ∧
      c ≤ r15APRPipeB G b v +
        r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) + 39 := by
  obtain ⟨N1, Ns, h1, hN1, hs, hr, hc⟩ := r15APRSolvePipe_full G b v hconn h
  have hNs := (r15APSZSolver_unique G b hs).2
  exact ⟨N1, Ns, h1, hN1, hs, by omega, hr, by omega, by omega⟩

end Gat
end TreeCalculus
