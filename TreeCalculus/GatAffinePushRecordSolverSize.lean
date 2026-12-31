/-
UNCOMPILED N2 push-wave draft (core F2 / SolverTail review T1). No local
Lean/lake was run; no remote check. Imports ONLY the targeted-compiled,
reviewed `GatAffinePushRecordSolverTail` (and through it SolverSat and the
frozen core five at the original checkpoint); changes no prior byte.

# Serialized instance size, actual witness size, and input-only counts

Size measure: Verify's `r15APSize` (leaf 1, stem `+1`, fork `+1`: the node count
of the serialized tree), not any other size function, and never a count of
bits or bytes.

* `r15APSZ_instance_lower`: the actual canonical instance
  `r15APInstance G b = fork ⌜n⌝ (list of m edge codes)` has
  `n + 2·m + 3 ≤ r15APSize`, hence `n + 1 ≤ s` and `m ≤ s` (`r15APSZ_dims`),
  `s := r15APSize (r15APInstance G b)`. Tight at `n = m = 0`
  (`r15APSZ_control_empty`: size 3).
* `r15APSZ_witness`: the ACTUAL returned witness
  `r15APRawCode (r15AffinePushSolveRaw G b)` has size `≤ r15APSZWitB n m =
  2n(m+4) + n + 5`: table branch `≤ 3n + 3` (n booleans); walk branch from the
  original Forest `r15AffinePushCycle_length` (`≤ 2(n−1)+1` steps; `n ≥ 1` is
  forced there by the edge's endpoint), each step a unary edge index `< m` plus a
  boolean, the start label a unary numeral `< n`.
* Scalar restatements in `s`, by monotonicity of the closed bounds:
  - `r15APSZSolver_unique`: EVERY EvalC run of the actual solver tree
    `r15APSolver` on `r15APInstance G b` returns that witness with count
    `≤ r15APSTSolveB s s + 18` (SolverTail's uniqueness, same run);
  - `r15APSZ_witness_scalar`: witness size `≤ r15APSZWitB s s`;
  - `r15APSZ_rawBound`: Verify's `r15APRawBound inst raw s` for THIS instance
    and THIS witness is `≤ r15APSZVerB s`, so the actual compiled verifier
    `r15APVerifier`, on `fork inst raw`, returns `gtBool true` with count
    `≤ r15APSZVerB s + 18` on every run (`r15APSZVerifier_unique`).
  The output dependence of `RawBound` is eliminated only for the solver's own
  witness on canonical inputs, not for arbitrary candidate witnesses.

Scope. All functions of `s` here are closed polynomials (cubic: `r15APSTSolveB s s`
expands to `10000s³ + 40000s² + 50000s + 25000` by host arithmetic, which
is NOT a Lean statement; `r15APSZVerB s` is cubic as well). Nothing is
input-linear. EvalC counts compiler rules (a variable read has a fixed rule
weight whatever tree it names); not FO node counts `k`, copying, allocation,
space or physical cost. Canonical typed inputs only: no statement about
malformed or non-canonical trees. The solver and verifier are composed only as
two separate runs on the same witness, not as one tree, and no communicated
pipeline (RecordSolveExact, `PipeB`) is restated here.
-/
import TreeCalculus.GatAffinePushRecordSolverTail

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Sizes of serialized lists -/

theorem r15APSZList_lower : ∀ xs : List Tree, 2 * xs.length + 1 ≤ r15APSize (r15APList xs)
  | [] => by decide
  | x :: xs => by
    have h := r15APSZList_lower xs
    have hx := r15APSize_pos x
    have e : r15APSize (r15APList (x :: xs)) = r15APSize x + r15APSize (r15APList xs) + 1 := rfl
    rw [e, List.length_cons]
    omega

theorem r15APSZList_upper {α : Type} (f : α → Tree) (c : Nat)
    (hf : ∀ a, r15APSize (f a) + 1 ≤ c) :
    ∀ l : List α, r15APSize (r15APList (l.map f)) ≤ l.length * c + 1
  | [] => Nat.le_add_left 1 _
  | a :: l => by
    have h := r15APSZList_upper f c hf l
    have ha := hf a
    have hm : (l.length + 1) * c = l.length * c + c := Nat.succ_mul _ _
    have e : r15APSize (r15APList ((a :: l).map f)) =
        r15APSize (f a) + r15APSize (r15APList (l.map f)) + 1 := rfl
    rw [e, List.length_cons]
    omega

theorem r15APSZ_gtBool (x : Bool) : r15APSize (gtBool x) + 1 ≤ 3 := by
  cases x <;> decide

theorem r15APSZ_step {m : Nat} (s : r15AffineForestStep m) :
    r15APSize (r15APStepCode s) + 1 ≤ m + 4 := by
  have hb := r15APSZ_gtBool s.2
  have hs := s.1.isLt
  have e : r15APSize (r15APStepCode s) =
      r15APSize (Tree.num s.1.val) + r15APSize (gtBool s.2) + 1 := rfl
  rw [e, r15APSize_num]
  omega

/-! ## The actual serialized instance -/

theorem r15APSZ_instance_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APInstance G b) =
      r15APSize (Tree.num n) + r15APSize (r15APList (r15APEdgeList G b)) + 1 := rfl

theorem r15APSZ_instance_lower {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    n + 2 * m + 3 ≤ r15APSize (r15APInstance G b) := by
  have h := r15APSZList_lower (r15APEdgeList G b)
  have hl : (r15APEdgeList G b).length = m := List.length_ofFn
  rw [hl] at h
  have hs := r15APSZ_instance_size G b
  have hnum := r15APSize_num n
  omega

/-- **Both dimensions are below the serialized instance size.** -/
theorem r15APSZ_dims {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    n + 1 ≤ r15APSize (r15APInstance G b) ∧ m ≤ r15APSize (r15APInstance G b) := by
  have h := r15APSZ_instance_lower G b
  exact ⟨by omega, by omega⟩

/-- Control: the empty instance has size exactly `n + 2m + 3 = 3`. -/
theorem r15APSZ_control_empty (G : r15AffineGraph 0 0) (b : r15AffineOffset 0) :
    r15APSize (r15APInstance G b) = 3 := by
  have hl : r15APEdgeList G b = [] := List.eq_nil_of_length_eq_zero List.length_ofFn
  have e := r15APSZ_instance_size G b
  rw [hl] at e
  have h1 : r15APSize (Tree.num 0) = 1 := rfl
  have h2 : r15APSize (r15APList ([] : List Tree)) = 1 := rfl
  omega

/-! ## The actual returned witness -/

def r15APSZWitB (n m : Nat) : Nat := 2 * n * (m + 4) + n + 5

theorem r15APSZ_table {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) ≤ n * 3 + 1 := by
  rw [← r15APTable_code G b]
  have h := r15APSZList_upper (fun v => gtBool (r15AffinePushAssignment G b v)) 3
    (fun v => r15APSZ_gtBool _) (List.finRange n)
  rw [List.length_finRange] at h
  exact h

theorem r15APSZ_walk {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) :
    r15APSize (r15APWalkOut G e) ≤ 2 * n * (m + 4) + n + 2 := by
  have hn := (G.src e).isLt
  have hr := (r15AffinePushLabel G (G.src e)).isLt
  have hc := Nat.le_trans (Nat.le_of_eq (r15AffinePushErase_length (r15AffinePushCycle G e)))
    (r15AffinePushCycle_length G e)
  have hlen : (r15AffinePushErase (r15AffinePushCycle G e)).length ≤ 2 * n := by omega
  have hS := r15APSZList_upper r15APStepCode (m + 4) (fun s => r15APSZ_step s)
    (r15AffinePushErase (r15AffinePushCycle G e))
  have hM : (r15AffinePushErase (r15AffinePushCycle G e)).length * (m + 4) ≤
      2 * n * (m + 4) := Nat.mul_le_mul_right (m + 4) hlen
  have e1 : r15APSize (r15APWalkOut G e) =
      r15APSize (Tree.num (r15AffinePushLabel G (G.src e)).val) +
        r15APSize (r15APList ((r15AffinePushErase (r15AffinePushCycle G e)).map r15APStepCode))
        + 1 := rfl
  rw [e1, r15APSize_num]
  omega

/-- **The actual witness returned by the solver has size `≤ 2n(m+4) + n + 5`.** -/
theorem r15APSZ_witness {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) ≤ r15APSZWitB n m := by
  have hW : r15APSZWitB n m = 2 * n * (m + 4) + n + 5 := rfl
  cases hd : r15AffinePushDefect G b with
  | none =>
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork .leaf (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode]
    rw [hraw]
    have ht := r15APSZ_table G b
    have h8 : 2 * n * 4 ≤ 2 * n * (m + 4) := Nat.mul_le_mul_left (2 * n) (by omega)
    have e1 : r15APSize (.fork .leaf (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b)))) =
        1 + r15APSize (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) + 1 := rfl
    rw [e1]
    omega
  | some e =>
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf) (r15APWalkOut G e) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode, r15APWalkOut,
        r15APStepsCode]
    rw [hraw]
    have hw := r15APSZ_walk G e
    have e1 : r15APSize (.fork (.stem .leaf) (r15APWalkOut G e)) =
        2 + r15APSize (r15APWalkOut G e) + 1 := rfl
    rw [e1]
    omega

/-! ## Monotonicity of the closed bounds -/

theorem r15APSZ_witB_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    r15APSZWitB n m ≤ r15APSZWitB n' m' := by
  have e : r15APSZWitB n m = 2 * n * (m + 4) + n + 5 := rfl
  have e' : r15APSZWitB n' m' = 2 * n' * (m' + 4) + n' + 5 := rfl
  have h : 2 * n * (m + 4) ≤ 2 * n' * (m' + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.add_le_add_right hm 4)
  omega

theorem r15APSZ_solveB_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    r15APSTSolveB n m ≤ r15APSTSolveB n' m' := by
  have eP : r15APSTParK m = 2000 * m + 7000 := rfl
  have eP' : r15APSTParK m' = 2000 * m' + 7000 := rfl
  have hP : r15APSTParK m ≤ r15APSTParK m' := by omega
  have hnP : n * r15APSTParK m ≤ n' * r15APSTParK m' := Nat.mul_le_mul hn hP
  have eT : r15APSTTabK n m = n * r15APSTParK m + 5000 := rfl
  have eT' : r15APSTTabK n' m' = n' * r15APSTParK m' + 5000 := rfl
  have hT : r15APSTTabK n m ≤ r15APSTTabK n' m' := by omega
  have eD : r15APSTDefK n m = 2 * (n * r15APSTParK m) + 4000 * n + 16000 := rfl
  have eD' : r15APSTDefK n' m' = 2 * (n' * r15APSTParK m') + 4000 * n' + 16000 := rfl
  have hD : r15APSTDefK n m ≤ r15APSTDefK n' m' := by omega
  have eE : r15APSTDefEnd n = 4000 * n + 5000 := rfl
  have eE' : r15APSTDefEnd n' = 4000 * n' + 5000 := rfl
  have hmD : m * r15APSTDefK n m ≤ m' * r15APSTDefK n' m' := Nat.mul_le_mul hm hD
  have hnT : n * r15APSTTabK n m ≤ n' * r15APSTTabK n' m' := Nat.mul_le_mul hn hT
  have e2 : r15APSTSolve2B n m =
      m * r15APSTDefK n m + r15APSTDefEnd n + n * r15APSTTabK n m + 4000 := rfl
  have e2' : r15APSTSolve2B n' m' =
      m' * r15APSTDefK n' m' + r15APSTDefEnd n' + n' * r15APSTTabK n' m' + 4000 := rfl
  have h2 : r15APSTSolve2B n m ≤ r15APSTSolve2B n' m' := by omega
  have eK : r15APSBNextK n = 4000 * n + 6000 := rfl
  have eK' : r15APSBNextK n' = 4000 * n' + 6000 := rfl
  have hK : r15APSBNextK n ≤ r15APSBNextK n' := by omega
  have hmK : m * r15APSBNextK n ≤ m' * r15APSBNextK n' := Nat.mul_le_mul hm hK
  have eS : r15APSBSatStep n m = m * r15APSBNextK n + 5000 * n + 13000 := rfl
  have eS' : r15APSBSatStep n' m' = m' * r15APSBNextK n' + 5000 * n' + 13000 := rfl
  have hS : r15APSBSatStep n m ≤ r15APSBSatStep n' m' := by omega
  have hnS : (n + 1) * r15APSBSatStep n m ≤ (n' + 1) * r15APSBSatStep n' m' :=
    Nat.mul_le_mul (Nat.add_le_add_right hn 1) hS
  have eB : r15APSTSolveB n m =
      1000 * (n + 1) + (n + 1) * r15APSBSatStep n m + r15APSTSolve2B n m + 2000 := rfl
  have eB' : r15APSTSolveB n' m' =
      1000 * (n' + 1) + (n' + 1) * r15APSBSatStep n' m' + r15APSTSolve2B n' m' + 2000 := rfl
  omega

/-! ## The solver in one scalar input size -/

/-- **Every EvalC run of the actual solver tree** on the canonical instance of
serialized size `s` returns the actual witness with count `≤ r15APSTSolveB s s + 18`. -/
theorem r15APSZSolver_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APSolver (r15APInstance G b) r c) :
    r = r15APRawCode (r15AffinePushSolveRaw G b) ∧
      c ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) + 18 := by
  obtain ⟨hr, hc⟩ := r15APSTSolver_unique G b h
  obtain ⟨hn, hm⟩ := r15APSZ_dims G b
  have hmono := r15APSZ_solveB_mono (n := n) (m := m) (n' := r15APSize (r15APInstance G b))
    (m' := r15APSize (r15APInstance G b)) (by omega) hm
  exact ⟨hr, by omega⟩

/-- The same run exists (SolverTail's entry run), now bounded in `s`. -/
theorem r15APSZSolver_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (N + 18) ∧
      N ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) := by
  obtain ⟨N, h, hN⟩ := r15APSTSolver_bound G b
  obtain ⟨hn, hm⟩ := r15APSZ_dims G b
  have hmono := r15APSZ_solveB_mono (n := n) (m := m) (n' := r15APSize (r15APInstance G b))
    (m' := r15APSize (r15APInstance G b)) (by omega) hm
  exact ⟨N, h, by omega⟩

theorem r15APSZ_witness_scalar {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) ≤
      r15APSZWitB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) := by
  obtain ⟨hn, hm⟩ := r15APSZ_dims G b
  exact Nat.le_trans (r15APSZ_witness G b) (r15APSZ_witB_mono (by omega) hm)

/-! ## The verifier on the same witness, input-only -/

def r15APSZInstB (s : Nat) : Nat := 6000 * s + s * (4000 * s) + 3000

def r15APSZVerB (s : Nat) : Nat :=
  r15APSZInstB s + 6000 * r15APSZWitB s s + 11000 * s +
    r15APSZWitB s s * (3000 * s + 30000) + 20000

/-- **Verify's output-dependent bound, for this instance and the solver's own
witness, is below a function of the instance size alone.** -/
theorem r15APSZ_rawBound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (r15APSize (r15APInstance G b)) ≤ r15APSZVerB (r15APSize (r15APInstance G b)) := by
  have hs := r15APSZ_instance_size G b
  have hR := r15APSZ_witness_scalar G b
  have hA : r15APSize (Tree.num n) ≤ r15APSize (r15APInstance G b) := by
    omega
  have hE : r15APSize (r15APList (r15APEdgeList G b)) ≤ r15APSize (r15APInstance G b) := by
    omega
  have hI : r15APInstBound (r15APInstance G b) =
      1000 * r15APSize (Tree.num n) + 5000 * r15APSize (r15APList (r15APEdgeList G b)) +
        r15APSize (r15APList (r15APEdgeList G b)) * (4000 * r15APSize (Tree.num n)) + 3000 := rfl
  have hX : r15APInstE (r15APInstance G b) = r15APList (r15APEdgeList G b) := rfl
  have hRB : r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (r15APSize (r15APInstance G b)) =
      r15APInstBound (r15APInstance G b) +
        6000 * r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) +
        5000 * r15APSize (r15APInstE (r15APInstance G b)) +
        r15APSize (r15APInstE (r15APInstance G b)) * 6000 +
        r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) *
          (3000 * r15APSize (r15APInstance G b) + 30000) + 20000 := rfl
  rw [hX] at hRB
  have hEA : r15APSize (r15APList (r15APEdgeList G b)) * (4000 * r15APSize (Tree.num n)) ≤
      r15APSize (r15APInstance G b) * (4000 * r15APSize (r15APInstance G b)) :=
    Nat.mul_le_mul hE (Nat.mul_le_mul_left 4000 hA)
  have hRm : r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) *
        (3000 * r15APSize (r15APInstance G b) + 30000) ≤
      r15APSZWitB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) *
        (3000 * r15APSize (r15APInstance G b) + 30000) :=
    Nat.mul_le_mul_right _ hR
  have hIB : r15APSZInstB (r15APSize (r15APInstance G b)) =
      6000 * r15APSize (r15APInstance G b) +
        r15APSize (r15APInstance G b) * (4000 * r15APSize (r15APInstance G b)) + 3000 := rfl
  have hV : r15APSZVerB (r15APSize (r15APInstance G b)) =
      r15APSZInstB (r15APSize (r15APInstance G b)) +
        6000 * r15APSZWitB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) +
        11000 * r15APSize (r15APInstance G b) +
        r15APSZWitB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) *
          (3000 * r15APSize (r15APInstance G b) + 30000) + 20000 := rfl
  omega

/-- **The actual verifier tree accepts the solver's witness** with a count bounded
by the instance size alone. -/
theorem r15APSZVerifier_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APVerifier
      (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) (gtBool true)
      (N + 18) ∧ N ≤ r15APSZVerB (r15APSize (r15APInstance G b)) := by
  obtain ⟨N, h, hN⟩ := r15APVerifier_evalC (r15APInstance G b)
    (r15APRawCode (r15AffinePushSolveRaw G b))
  rw [r15APChkRawT_code, r15AffinePushSolveRaw_checked] at h
  exact ⟨N, h, Nat.le_trans hN (r15APSZ_rawBound G b)⟩

/-- **Every EvalC run of the actual verifier tree** on the instance and the
solver's witness returns `true` with count `≤ r15APSZVerB s + 18`. -/
theorem r15APSZVerifier_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APVerifier
      (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) r c) :
    r = gtBool true ∧ c ≤ r15APSZVerB (r15APSize (r15APInstance G b)) + 18 := by
  obtain ⟨N, h', hN⟩ := r15APSZVerifier_bound G b
  obtain ⟨hr, hc⟩ := h.det h'
  exact ⟨hr, by omega⟩

/-- **Solve, then check the same witness**: two separate actual runs (solver
tree, then verifier tree on `fork inst raw`), each bounded in `s` alone. -/
theorem r15APSZSolveCheck {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N1 N2,
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (N1 + 18) ∧
      N1 ≤ r15APSTSolveB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) (gtBool true)
        (N2 + 18) ∧
      N2 ≤ r15APSZVerB (r15APSize (r15APInstance G b)) ∧
      r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) ≤
        r15APSZWitB (r15APSize (r15APInstance G b)) (r15APSize (r15APInstance G b)) := by
  obtain ⟨N1, h1, hN1⟩ := r15APSZSolver_bound G b
  obtain ⟨N2, h2, hN2⟩ := r15APSZVerifier_bound G b
  exact ⟨N1, N2, h1, hN1, h2, hN2, r15APSZ_witness_scalar G b⟩

/-! ## Closed-arithmetic controls (kernel `rfl`) -/

theorem r15APSZ_control_values :
    r15APSTSolveB 3 3 = 805000 ∧ r15APSZWitB 3 3 = 50 ∧ r15APSZVerB 3 = 2360000 := ⟨rfl, rfl, rfl⟩

end Gat
end TreeCalculus
