/-
UNCOMPILED N2 push-wave draft: exact component statements for the record →
solver bridge (bridge review R1, B1/B2). No local Lean/lake was run; no remote
check. Imports ONLY the frozen, targeted-compiled `GatAffinePushRecordSolve`
(and through it the reviewed network/core closure). One new layer.

Bridge review B1: the composite theorems of `GatAffinePushRecordSolve` say
only that SOME run exists with a total count; their component bounds can be
satisfied by moving all mass into the unbounded solver count. This module
exports, for the SAME input and the SAME composed run:
* the actual pipeline run `EvalC r15APRPipeline (r15APRPipeInput G b v) (stem inst) (N1+18)`
  (or `leaf` on refusal) with `N1 ≤ r15APRPipeB G b v`;
* the actual solver run `EvalC r15APSolver inst raw (N2+18)`;
* for solve-and-check, the actual verifier run
  `EvalC r15APVerifier (fork inst raw) tt (Nv+18)` with `Nv ≤ r15APRawBound inst raw n`;
* the composed run whose count is exactly the sum of those component counts
  plus the combinator steps.
Because every EvalC run is deterministic (`Tree.EvalC.det`), each component
count is the UNIQUE count of that component on that input, so the component
bounds are meaningful. The `_split` theorems state it directly: for ANY run of
the composed tree and ANY runs of the components on these inputs, the composed
result and count are fixed by the component counts, and the pipeline (and
verifier) counts obey their bounds. The `_full` theorems package result AND
total count uniqueness (bridge review B2) for both pipes and both branches.

`r15APRW_leaf_inv`/`r15APRWc_leaf_inv`: any EvalC run of a dispatcher on `leaf`
returns `leaf` in exactly 1 step. This is an output/count fact, not a general
trace theorem, and it does not connect a failing delivery round to refusal
(network review S2 stays open).

Unchanged scope: canonical host-supplied input `r15APRPipeInput G b v`
(round-0 incident snapshot, inbox table, numerals `n m v`, round count `n-1`);
acceptance only when every edge's source is reachable from `v` (one component
carries all edges; isolated vertices allowed); solver count unbounded (core
F2); no funding, debit or realization; no authentication or replay claim; no
raw-input validation; axioms unaudited.
-/
import TreeCalculus.GatAffinePushRecordSolve

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Dispatchers: exact counts -/

theorem r15APRWc_leaf : Tree.EvalC r15APRWc .leaf .leaf 1 :=
  Tree.EvalC.tleaf _ _ _

theorem r15APRWc_stem {inst r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolveCheck inst r c) :
    Tree.EvalC r15APRWc (.stem inst) r (c + 1) :=
  Tree.EvalC.tstem h

/-- Any run of the solver dispatcher on `leaf` returns `leaf` in exactly 1 step. -/
theorem r15APRW_leaf_inv {r : Tree} {c : Nat} (h : Tree.EvalC r15APRW .leaf r c) :
    r = .leaf ∧ c = 1 :=
  h.det r15APRW_leaf

/-- Any run of the solve-and-check dispatcher on `leaf` returns `leaf` in exactly 1 step. -/
theorem r15APRWc_leaf_inv {r : Tree} {c : Nat} (h : Tree.EvalC r15APRWc .leaf r c) :
    r = .leaf ∧ c = 1 :=
  h.det r15APRWc_leaf

/-! ## Unique component counts and their bounds -/

/-- Every run of the pipeline on this input, when `v` reaches every edge, is the
validated `stem` of the solver instance, at a count bounded by `PipeB + 18`. -/
theorem r15APRPipeline_inst_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) r c) :
    r = .stem (r15APInstance G b) ∧ c ≤ r15APRPipeB G b v + 18 := by
  obtain ⟨N, hp, hN⟩ := r15APRPipeline_inst G b v hconn
  obtain ⟨hr, hc⟩ := h.det hp
  exact ⟨hr, by omega⟩

/-- Every run of the pipeline on this input, when some edge is unreachable, is
the refusal `leaf`, at a count bounded by `PipeB + 18`. -/
theorem r15APRPipeline_refuse_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (e : Fin m) (he : ¬ Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) r c) :
    r = .leaf ∧ c ≤ r15APRPipeB G b v + 18 := by
  obtain ⟨N, hp, hN⟩ := r15APRPipeline_refuse G b v e he
  obtain ⟨hr, hc⟩ := h.det hp
  exact ⟨hr, by omega⟩

/-- Every run of the compiled verifier on the solver's own output accepts, at a
count bounded by `r15APRawBound … + 18`. -/
theorem r15APRVerifier_solver_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APVerifier
      (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) r c) :
    r = Tree.tt ∧
      c ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n + 18 := by
  obtain ⟨N, hv, hN⟩ := r15APVerifier_solver G b
  obtain ⟨hr, hc⟩ := h.det hv
  exact ⟨hr, by omega⟩

/-! ## Solve pipe: exact components, split and full determinism -/

/-- **Messages → validated selection → solver, with the component runs.** -/
theorem r15APRSolvePipe_exact {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 N2,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (N2 + 18) ∧
      Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v)
        (r15APRawCode (r15AffinePushSolveRaw G b)) ((N1 + 18) + (N2 + 18 + 1) + 2) := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_inst G b v hconn
  obtain ⟨N2, h2⟩ := r15APSolver_code G b
  have hcomp := r15NetCompose_cost h1 (r15APRW_stem h2)
  exact ⟨N1, N2, h1, hN1, h2, hcomp⟩

/-- For ANY composed run and ANY component runs on these inputs, the result is
the witness and the count is exactly the component sum. -/
theorem r15APRSolvePipe_split {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c c1 c2 : Nat}
    (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c)
    (h1 : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) c1)
    (h2 : Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) c2) :
    r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ c = c1 + (c2 + 1) + 2 ∧
      c1 ≤ r15APRPipeB G b v + 18 :=
  have hcomp := r15NetCompose_cost h1 (r15APRW_stem h2)
  have hd := h.det hcomp
  ⟨hd.1, hd.2, (r15APRPipeline_inst_unique G b v hconn h1).2⟩

/-- **Full determinism (result and count).** Every run of the solve pipe on this
input has the witness as result and a count equal to the component sum of the
actual pipeline and solver runs exported here. -/
theorem r15APRSolvePipe_full {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c) :
    ∃ N1 N2,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (N2 + 18) ∧
      r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ c = (N1 + 18) + (N2 + 18 + 1) + 2 := by
  obtain ⟨N1, N2, h1, hN1, h2, hcomp⟩ := r15APRSolvePipe_exact G b v hconn
  obtain ⟨hr, hc⟩ := h.det hcomp
  exact ⟨N1, N2, h1, hN1, h2, hr, hc⟩

/-- Refusal with the actual pipeline run exported. -/
theorem r15APRSolvePipe_refuse_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_refuse G b v e he
  have hcomp := r15NetCompose_cost h1 r15APRW_leaf
  exact ⟨N1, h1, hN1, hcomp⟩

theorem r15APRSolvePipe_refuse_split {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c c1 : Nat}
    (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c)
    (h1 : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf c1) :
    r = .leaf ∧ c = c1 + 1 + 2 ∧ c1 ≤ r15APRPipeB G b v + 18 :=
  have hcomp := r15NetCompose_cost h1 r15APRW_leaf
  have hd := h.det hcomp
  ⟨hd.1, hd.2, (r15APRPipeline_refuse_unique G b v e he h1).2⟩

theorem r15APRSolvePipe_refuse_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ r = .leaf ∧ c = (N1 + 18) + 1 + 2 := by
  obtain ⟨N1, h1, hN1, hcomp⟩ := r15APRSolvePipe_refuse_exact G b v e he
  obtain ⟨hr, hc⟩ := h.det hcomp
  exact ⟨N1, h1, hN1, hr, hc⟩

/-! ## Solve-and-check pipe: exact components, split and full determinism -/

/-- **Messages → validated selection → one solver run → compiled verifier,
with the component runs.** -/
theorem r15APRSolveCheckPipe_exact {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((N1 + 18) + ((((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) + 1) + 2) := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_inst G b v hconn
  obtain ⟨Ns, hs⟩ := r15APSolver_code G b
  obtain ⟨Nv, hv, hNv⟩ := r15APVerifier_solver G b
  have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
  have hcomp := r15NetCompose_cost h1 (r15APRWc_stem hsc)
  exact ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv, hcomp⟩

theorem r15APRSolveCheckPipe_split {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c c1 c2 c3 : Nat}
    (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c)
    (h1 : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) c1)
    (h2 : Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) c2)
    (h3 : Tree.EvalC r15APVerifier
      (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt c3) :
    r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
      c = c1 + (((c2 + 3) + (c3 + 3) + 2) + 1) + 2 ∧
      c1 ≤ r15APRPipeB G b v + 18 ∧
      c3 ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n + 18 :=
  have hsc := r15NetCompose_cost (r15APRPair_run h2) (r15APRPair_run h3)
  have hcomp := r15NetCompose_cost h1 (r15APRWc_stem hsc)
  have hd := h.det hcomp
  ⟨hd.1, hd.2, (r15APRPipeline_inst_unique G b v hconn h1).2,
    (r15APRVerifier_solver_unique G b h3).2⟩

theorem r15APRSolveCheckPipe_full {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ∧
      r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
      c = (N1 + 18) + ((((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) + 1) + 2 := by
  obtain ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv, hcomp⟩ := r15APRSolveCheckPipe_exact G b v hconn
  obtain ⟨hr, hc⟩ := h.det hcomp
  exact ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv, hr, hc⟩

theorem r15APRSolveCheckPipe_refuse_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_refuse G b v e he
  have hcomp := r15NetCompose_cost h1 r15APRWc_leaf
  exact ⟨N1, h1, hN1, hcomp⟩

theorem r15APRSolveCheckPipe_refuse_split {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c c1 : Nat}
    (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c)
    (h1 : Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf c1) :
    r = .leaf ∧ c = c1 + 1 + 2 ∧ c1 ≤ r15APRPipeB G b v + 18 :=
  have hcomp := r15NetCompose_cost h1 r15APRWc_leaf
  have hd := h.det hcomp
  ⟨hd.1, hd.2, (r15APRPipeline_refuse_unique G b v e he h1).2⟩

theorem r15APRSolveCheckPipe_refuse_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ r = .leaf ∧ c = (N1 + 18) + 1 + 2 := by
  obtain ⟨N1, h1, hN1, hcomp⟩ := r15APRSolveCheckPipe_refuse_exact G b v e he
  obtain ⟨hr, hc⟩ := h.det hcomp
  exact ⟨N1, h1, hN1, hr, hc⟩

end Gat
end TreeCalculus
