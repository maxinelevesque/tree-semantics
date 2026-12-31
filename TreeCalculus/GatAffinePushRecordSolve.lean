/-
UNCOMPILED N2 push-wave draft (roadmap E → C bridge). No local Lean/lake was
run; no remote check. One new layer: imports the targeted-compiled network
pipeline (`GatAffinePushRecordSelect`), the reviewed-with-limits core solver
closure materialized from the original checkpoint (`GatAffinePushSolver`
→ Realize → VerifyCode → Verify → Forest; not root-integrated, not
aggregate-validated), and the accepted `GatNetwork15Relay` (`r15NetCompose_cost`).

# From executed record messages to the core solver's witness, on the SAME instance

1. Encoding: `r15APRTList l = r15APList l` and
   `r15APRInstanceTree G b = r15APInstance G b` (the solver's instance format).
2. Dispatcher `r15APRW = fork (fork leaf r15APSolver) leaf`: by the accepted
   EvalC triage rules, `W leaf = leaf` (1 step) and `W (stem inst)` runs the
   solver on `inst` (+1 step). No function tables are merged.
3. `r15APRSolvePipe = gfbComp r15APRW r15APRPipeline`: ONE EvalC execution
   from the host-supplied round-0 incident snapshot, inbox table and numerals
   performs the executed record rounds, the executed selection/validation,
   and the compiled core solver; it returns the solver's encoded raw answer
   `r15APRawCode (r15AffinePushSolveRaw G b)` (assignment table or odd closed
   walk: the WITNESS) when peer `v` reaches every edge, and `leaf` (refusal)
   when some edge is unreachable. The native checker accepts that witness
   (`r15AffinePushSolveRaw_checked`, `r15AffinePushCheckRaw_sound`).
4. `r15APRSolveCheckPipe`: the same, but the stem branch runs ONE solver
   execution through a pairing combinator and then the compiled core verifier
   on `fork inst raw`, returning `fork (fork inst raw) tt`: instance, witness
   and the actual verifier result from one solver run.

Costs. Each statement gives one actual EvalC run whose step count is an
explicit sum of component counts: pipeline `N1 + 18` with `N1 ≤
r15APRPipeB` (data-dependent recursive bound, not a closed polynomial),
solver `N2 + 18` with `N2` UNBOUNDED here (core F2), verifier `Nv + 18` with
`Nv ≤ r15APRawBound …`, plus the stated combinator steps. No allowance is
debited anywhere; no funding or realization is claimed.

Scope (unchanged from the network review): centralized synchronous executed
communication from host-supplied incident records, inbox table, numerals
`n m v` and round count `n-1`; the selected peer's component must contain
every edge (isolated vertices allowed); otherwise refusal (no renumbering, no
multi-component communication). Sender addresses are not authenticated;
replay/forgery resistance is not claimed. Canonical inputs only (no raw
snapshot decode, network review S1). Core limits F1–F5 apply to the solver and
verifier; the realizer/driver are not used.
-/
import TreeCalculus.GatAffinePushRecordSelect
import TreeCalculus.GatAffinePushSolver
import TreeCalculus.GatNetwork15Relay

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Same-instance encoding -/

theorem r15APRTList_eq : ∀ l : List Tree, r15APRTList l = r15APList l
  | [] => rfl
  | t :: ts => by
    show Tree.fork t (r15APRTList ts) = Tree.fork t (r15APList ts)
    rw [r15APRTList_eq ts]

/-- The selector's instance tree IS the core solver's instance encoding. -/
theorem r15APRInstanceTree_eq {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APRInstanceTree G b = r15APInstance G b :=
  congrArg (Tree.fork (Tree.num n)) (r15APRTList_eq _)

/-! ## Closed combinators (no function-table merge) -/

/-- Stem/leaf dispatcher in front of the core solver. -/
def r15APRW : Tree := .fork (.fork .leaf r15APSolver) .leaf

theorem r15APRW_leaf : Tree.EvalC r15APRW .leaf .leaf 1 :=
  Tree.EvalC.tleaf _ _ _

theorem r15APRW_stem {inst r : Tree} {c : Nat} (h : Tree.EvalC r15APSolver inst r c) :
    Tree.EvalC r15APRW (.stem inst) r (c + 1) :=
  Tree.EvalC.tstem h

/-- Pairing: `r15APRPair f` maps `z` to `fork z (f z)` (one run of `f`). -/
def r15APRPair (f : Tree) : Tree := .fork (.stem .leaf) f

theorem r15APRPair_run {f z y : Tree} {c : Nat} (h : Tree.EvalC f z y c) :
    Tree.EvalC (r15APRPair f) z (.fork z y) (c + 3) :=
  (Tree.EvalC.s (Tree.EvalC.leaf z) h (Tree.EvalC.stem z y)).cast (by omega)

/-- One solver run, then the verifier on `fork inst raw`; keeps all three. -/
def r15APRSolveCheck : Tree := gfbComp (r15APRPair r15APVerifier) (r15APRPair r15APSolver)

/-- Dispatcher in front of solve-and-check. -/
def r15APRWc : Tree := .fork (.fork .leaf r15APRSolveCheck) .leaf

def r15APRSolvePipe : Tree := gfbComp r15APRW r15APRPipeline
def r15APRSolveCheckPipe : Tree := gfbComp r15APRWc r15APRPipeline

/-! ## The actual pipeline input and its bound -/

/-- Host-supplied input: numerals `n m v`, round count `n-1`, round-0 incident
snapshot and inbox table (none of these is computed or authenticated here). -/
def r15APRPipeInput {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (v : Fin n) :
    Tree :=
  .fork (.fork (Tree.num n) (.fork (Tree.num m) (Tree.num v.val)))
    (.fork (Tree.num (n - 1)) (.fork (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G 0))
      (r15APRInboxes (r15APRSchedIns G) 0 n)))

/-- The pipeline's proved weight bound (`r15APRGossipPipeline_evalC`). -/
def r15APRPipeB {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (v : Fin n) : Nat :=
  r15APRSchedB (fun k => r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n
      (r15APRSchedX n m) (r15APRSenderPred G k) (r15APRSchedIns G)) 0 n) 0 (n - 1) +
    r15APRSelB n m v.val
      (r15APRStates (fun w => r15APRState w
        (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
      (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) + 1000

/-- The validated pipeline returns `stem` of the solver's instance. -/
theorem r15APRPipeline_inst {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N, Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N + 18) ∧
      N ≤ r15APRPipeB G b v := by
  obtain ⟨N, h, hN⟩ := r15APRGossipPipeline_evalC G b v
  rw [r15APRGossipSelect_ok G b v hconn, r15APRInstanceTree_eq] at h
  exact ⟨N, h, hN⟩

/-- The validated pipeline refuses when some edge is unreachable from `v`. -/
theorem r15APRPipeline_refuse {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (e : Fin m) (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N, Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N + 18) ∧
      N ≤ r15APRPipeB G b v := by
  obtain ⟨N, h, hN⟩ := r15APRGossipPipeline_evalC G b v
  rw [r15APRGossipSelect_refuse G b v e he] at h
  exact ⟨N, h, hN⟩

/-! ## Messages → selection → solver: witness retained, refusal preserved -/

/-- **One EvalC execution from the executed record rounds to the core solver's
witness, on the same `(G, b)`.** -/
theorem r15APRSolvePipe_ok {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 N2, Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v)
        (r15APRawCode (r15AffinePushSolveRaw G b)) ((N1 + 18) + (N2 + 18 + 1) + 2) ∧
      N1 ≤ r15APRPipeB G b v := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_inst G b v hconn
  obtain ⟨N2, h2⟩ := r15APSolver_code G b
  exact ⟨N1, N2, r15NetCompose_cost h1 (r15APRW_stem h2), hN1⟩

/-- Refusal is preserved through the dispatcher: the solver is not run. -/
theorem r15APRSolvePipe_refuse {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (e : Fin m) (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1, Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) ∧
      N1 ≤ r15APRPipeB G b v := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_refuse G b v e he
  have hc : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) :=
    r15NetCompose_cost (u := N1 + 18) (v := 1) h1 r15APRW_leaf
  exact ⟨N1, hc, hN1⟩

/-- The returned witness is accepted by the native raw checker and is sound
(assignment satisfying every edge, or an odd closed walk ruling all out).
These are native facts about the same `r15AffinePushSolveRaw G b`, not an
in-run check (see `r15APRSolveCheckPipe_ok` for the in-run verifier). -/
theorem r15APRSolvePipe_witness_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffinePushCheckRaw G b (r15AffinePushSolveRaw G b) = true ∧
      r15AffinePushRawSound G b (r15AffinePushSolveRaw G b) :=
  ⟨r15AffinePushSolveRaw_checked G b,
    r15AffinePushCheckRaw_sound G b _ (r15AffinePushSolveRaw_checked G b)⟩

/-! ## One solver run, then the compiled verifier, keeping instance and witness -/

theorem r15APRSolveCheck_run {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ Ns Nv, Tree.EvalC r15APRSolveCheck (r15APInstance G b)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n := by
  obtain ⟨Ns, hs⟩ := r15APSolver_code G b
  obtain ⟨Nv, hv, hNv⟩ := r15APVerifier_solver G b
  exact ⟨Ns, Nv, r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv), hNv⟩

/-- **Messages → selection → one solver run → compiled verifier**, in ONE EvalC
execution: returns the same instance, its witness and the verifier's `tt`. -/
theorem r15APRSolveCheckPipe_ok {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 Ns Nv, Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((N1 + 18) + ((((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) + 1) + 2) ∧
      N1 ≤ r15APRPipeB G b v ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_inst G b v hconn
  obtain ⟨Ns, Nv, h2, hNv⟩ := r15APRSolveCheck_run G b
  exact ⟨N1, Ns, Nv, r15NetCompose_cost h1 (Tree.EvalC.tstem h2), hN1, hNv⟩

theorem r15APRSolveCheckPipe_refuse {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1, Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) ∧
      N1 ≤ r15APRPipeB G b v := by
  obtain ⟨N1, h1, hN1⟩ := r15APRPipeline_refuse G b v e he
  have hw : Tree.EvalC r15APRWc .leaf .leaf 1 := Tree.EvalC.tleaf _ _ _
  have hc : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) .leaf ((N1 + 18) + 1 + 2) :=
    r15NetCompose_cost (u := N1 + 18) (v := 1) h1 hw
  exact ⟨N1, hc, hN1⟩

/-- Every EvalC execution of the composed tree on this input has exactly this
result and step count (EvalC determinism). -/
theorem r15APRSolvePipe_det {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    (r : Tree) (c : Nat) (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c) :
    r = r15APRawCode (r15AffinePushSolveRaw G b) := by
  obtain ⟨N1, N2, h', _⟩ := r15APRSolvePipe_ok G b v hconn
  exact (h.det h').1

end Gat
end TreeCalculus
